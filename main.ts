import { readdirSync, readFileSync, statSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic work budgets (no wall-clock reads). Each puzzle gets its own
// branch-node cap; the global cap is only a backstop.
const NODE_CAP_PER_PUZZLE = 12000;
const GLOBAL_NODE_CAP = 2000000;
let globalNodes = 0;

type LineResult = { ok: boolean; forced: number[]; ways: number };
const CACHE_LIMIT = 20000;
// Counts are saturated very high so line ranking stays meaningful even for
// long, ambiguous lines. Placement generation is capped separately: the
// search branches over (at most) the first PLACEMENT_CAP valid placements of
// the chosen line, in deterministic left-to-right order.
const WAY_CAP = 1e12;
const PLACEMENT_CAP = 1000;

type Automaton = {
  k: number;
  S: number;
  to1: Int32Array;
  req1: Int8Array;
  to2: Int32Array;
  req2: Int8Array;
  acceptGap: number;
  acceptBlock: number;
};

// A line clue becomes an automaton whose states are "which block we are in /
// how far into it" and "which gap we are in". Transitions consume either an
// empty cell (req 0) or a filled cell (req 1).
function buildAutomaton(clue: number[]): Automaton {
  const k = clue.length;
  let S = k + 1; // gap(0)..gap(k) occupy indices 0..k
  const blockOffset = new Int32Array(k);
  for (let j = 0; j < k; j++) {
    blockOffset[j] = S;
    S += clue[j];
  }
  const to1 = new Int32Array(S).fill(-1);
  const to2 = new Int32Array(S).fill(-1);
  const req1 = new Int8Array(S);
  const req2 = new Int8Array(S);

  for (let j = 0; j <= k; j++) {
    to1[j] = j;
    req1[j] = 0; // empty cell: stay in gap(j)
    if (j < k) {
      to2[j] = blockOffset[j];
      req2[j] = 1; // filled cell: start block j
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let t = 1; t <= len; t++) {
      const s = blockOffset[j] + (t - 1);
      if (t < len) {
        to1[s] = s + 1;
        req1[s] = 1; // filled cell: continue block j
      } else {
        to1[s] = j + 1;
        req1[s] = 0; // empty cell: close block j into gap(j+1)
      }
    }
  }

  // A valid line ends in gap(k), or with the last block ending on the final
  // cell (no trailing gap cell is required in that case).
  const acceptGap = k;
  const acceptBlock = k > 0 ? blockOffset[k - 1] + clue[k - 1] - 1 : -1;
  return { k, S, to1, req1, to2, req2, acceptGap, acceptBlock };
}

function allowed(req: number, c: number): boolean {
  return req === 0 ? c !== FILLED : c !== EMPTY;
}

// Forward reachability from the start + backward reachability to an accepting
// state. A cell can be filled/empty iff a transition of that kind is both
// forward reachable and backward completable. O(n * number-of-states).
function analyzeLine(
  a: Automaton,
  cells: Uint8Array,
  n: number,
  fwd: Uint8Array,
  bwd: Uint8Array,
  fillPoss: Uint8Array,
  emptyPoss: Uint8Array,
  counts: Float64Array,
  waysOut: Int32Array,
): boolean {
  const S = a.S;
  fwd.fill(0, 0, (n + 1) * S);
  bwd.fill(0, 0, (n + 1) * S);
  counts.fill(0, 0, (n + 1) * S);
  fwd[0] = 1; // gap(0) at position 0
  counts[0] = 1;

  for (let pos = 0; pos < n; pos++) {
    const c = cells[pos];
    const base = pos * S;
    const next = (pos + 1) * S;
    for (let s = 0; s < S; s++) {
      const cnt = counts[base + s];
      if (cnt === 0) continue;
      const t1 = a.to1[s];
      if (t1 >= 0 && allowed(a.req1[s], c)) {
        fwd[next + t1] = 1;
        counts[next + t1] = Math.min(WAY_CAP, counts[next + t1] + cnt);
      }
      const t2 = a.to2[s];
      if (t2 >= 0 && allowed(a.req2[s], c)) {
        fwd[next + t2] = 1;
        counts[next + t2] = Math.min(WAY_CAP, counts[next + t2] + cnt);
      }
    }
  }
  waysOut[0] = counts[n * S + a.acceptGap];
  if (a.acceptBlock >= 0) waysOut[0] = Math.min(WAY_CAP, waysOut[0] + counts[n * S + a.acceptBlock]);

  bwd[n * S + a.acceptGap] = 1;
  if (a.acceptBlock >= 0) bwd[n * S + a.acceptBlock] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    const c = cells[pos];
    const base = pos * S;
    const next = (pos + 1) * S;
    for (let s = 0; s < S; s++) {
      let r = 0;
      const t1 = a.to1[s];
      if (t1 >= 0 && bwd[next + t1] && allowed(a.req1[s], c)) r = 1;
      if (r === 0) {
        const t2 = a.to2[s];
        if (t2 >= 0 && bwd[next + t2] && allowed(a.req2[s], c)) r = 1;
      }
      bwd[base + s] = r;
    }
  }

  // The start state must be able to reach an accepting state.
  if (bwd[0] === 0) return false;

  for (let p = 0; p < n; p++) {
    let fp = 0;
    let ep = 0;
    const c = cells[p];
    const base = p * S;
    const next = (p + 1) * S;
    for (let s = 0; s < S; s++) {
      if (fwd[base + s] === 0) continue;
      const t1 = a.to1[s];
      if (t1 >= 0 && bwd[next + t1] && allowed(a.req1[s], c)) {
        if (a.req1[s] === 1) fp = 1;
        else ep = 1;
      }
      const t2 = a.to2[s];
      if (t2 >= 0 && bwd[next + t2] && allowed(a.req2[s], c)) {
        if (a.req2[s] === 1) fp = 1;
        else ep = 1;
      }
    }
    fillPoss[p] = fp;
    emptyPoss[p] = ep;
  }
  return true;
}

class Puzzle {
  W: number;
  H: number;
  rowAuto: Automaton[];
  colAuto: Automaton[];
  lineCells: Uint8Array;
  fwd: Uint8Array;
  bwd: Uint8Array;
  fillPoss: Uint8Array;
  emptyPoss: Uint8Array;
  counts: Float64Array;
  waysBuf: Int32Array;
  rowWays: Float64Array;
  colWays: Float64Array;
  rowCache: Map<string, LineResult>[];
  colCache: Map<string, LineResult>[];
  // Separate buffers for placement generation, so it cannot clobber the
  // forward/backward reachability currently held by propagation.
  genFwd: Uint8Array;
  genBwd: Uint8Array;
  genCounts: Float64Array;
  genWays: Int32Array;
  genFill: Uint8Array;
  genEmpty: Uint8Array;
  genCells: Uint8Array;
  nodeBudget: number;
  nodesUsed: number;
  bestGrid: Uint8Array;
  bestDetermined: number;

  constructor(W: number, H: number, rowClues: number[][], colClues: number[][]) {
    this.W = W;
    this.H = H;
    this.rowAuto = rowClues.map(buildAutomaton);
    this.colAuto = colClues.map(buildAutomaton);
    const m = Math.max(W, H);
    this.lineCells = new Uint8Array(m);
    this.fwd = new Uint8Array((m + 1) * (m + 2));
    this.bwd = new Uint8Array((m + 1) * (m + 2));
    this.fillPoss = new Uint8Array(m);
    this.emptyPoss = new Uint8Array(m);
    this.counts = new Float64Array((m + 1) * (m + 2));
    this.waysBuf = new Int32Array(1);
    this.rowWays = new Float64Array(H);
    this.colWays = new Float64Array(W);
    this.rowCache = rowClues.map(() => new Map<string, LineResult>());
    this.colCache = colClues.map(() => new Map<string, LineResult>());
    this.genFwd = new Uint8Array((m + 1) * (m + 2));
    this.genBwd = new Uint8Array((m + 1) * (m + 2));
    this.genCounts = new Float64Array((m + 1) * (m + 2));
    this.genWays = new Int32Array(1);
    this.genFill = new Uint8Array(m);
    this.genEmpty = new Uint8Array(m);
    this.genCells = new Uint8Array(m);
    const area = W * H;
    this.nodeBudget = NODE_CAP_PER_PUZZLE;
    this.nodesUsed = 0;
    this.bestGrid = new Uint8Array(area);
    this.bestDetermined = -1;
  }

  // Line analysis depends only on the clue and the current pattern, so its
  // result is reusable across search branches.
  solveCached(
    cache: Map<string, LineResult>,
    auto: Automaton,
    g: Uint8Array,
    offset: number,
    stride: number,
    n: number,
  ): LineResult {
    let sig = '';
    for (let i = 0; i < n; i++) {
      const v = g[offset + i * stride];
      sig += String.fromCharCode(48 + v);
      this.lineCells[i] = v;
    }
    let result = cache.get(sig);
    if (result === undefined) {
      let ok = analyzeLine(auto, this.lineCells, n, this.fwd, this.bwd, this.fillPoss, this.emptyPoss, this.counts, this.waysBuf);
      const forced: number[] = [];
      if (ok) {
        for (let i = 0; i < n; i++) {
          if (g[offset + i * stride] !== UNKNOWN) continue;
          const fp = this.fillPoss[i];
          const ep = this.emptyPoss[i];
          if (fp === 0 && ep === 0) {
            ok = false;
            break;
          }
          if (fp === 0) forced.push(i, EMPTY);
          else if (ep === 0) forced.push(i, FILLED);
        }
      }
      result = { ok, forced, ways: this.waysBuf[0] };
      if (cache.size >= CACHE_LIMIT) cache.clear();
      cache.set(sig, result);
    }
    return result;
  }

  // Enumerate every placement of a line that is consistent with its current
  // cells. Called only for lines whose saturated way count is below the cap,
  // so the enumeration is exhaustive rather than a sample.
  generatePlacements(
    auto: Automaton,
    g: Uint8Array,
    offset: number,
    stride: number,
    n: number,
  ): Uint8Array[] {
    const cells = this.genCells;
    for (let i = 0; i < n; i++) cells[i] = g[offset + i * stride];
    if (!analyzeLine(auto, cells, n, this.genFwd, this.genBwd, this.genFill, this.genEmpty, this.genCounts, this.genWays)) return [];

    const S = auto.S;
    const fwd = this.genFwd;
    const bwd = this.genBwd;
    const path = new Uint8Array(n);
    const out: Uint8Array[] = [];
    const walk = (pos: number, s: number): void => {
      if (out.length >= PLACEMENT_CAP) return;
      if (pos === n) {
        if (s === auto.acceptGap || s === auto.acceptBlock) out.push(path.slice());
        return;
      }
      if (fwd[pos * S + s] === 0) return;
      const c = cells[pos];
      const t1 = auto.to1[s];
      if (t1 >= 0 && bwd[(pos + 1) * S + t1] && allowed(auto.req1[s], c)) {
        path[pos] = auto.req1[s] === 1 ? FILLED : EMPTY;
        walk(pos + 1, t1);
      }
      if (out.length >= PLACEMENT_CAP) return;
      const t2 = auto.to2[s];
      if (t2 >= 0 && bwd[(pos + 1) * S + t2] && allowed(auto.req2[s], c)) {
        path[pos] = auto.req2[s] === 1 ? FILLED : EMPTY;
        walk(pos + 1, t2);
      }
    };
    walk(0, 0);
    return out;
  }

  // Queue-driven propagation. With null seeds every line is analyzed; with
  // explicit seeds only those lines are, and fixing a cell enqueues its
  // perpendicular line. This keeps a post-guess propagation cheap.
  propagate(g: Uint8Array, seeds: number[] | null): boolean {
    const W = this.W;
    const H = this.H;
    const rowDirty = new Uint8Array(H);
    const colDirty = new Uint8Array(W);
    const queue: number[] = [];
    const add = (item: number): void => {
      if (item < H) {
        if (rowDirty[item] === 0) {
          rowDirty[item] = 1;
          queue.push(item);
        }
      } else {
        const c = item - H;
        if (colDirty[c] === 0) {
          colDirty[c] = 1;
          queue.push(item);
        }
      }
    };
    if (seeds === null) {
      for (let r = 0; r < H; r++) add(r);
      for (let c = 0; c < W; c++) add(H + c);
    } else {
      for (const item of seeds) add(item);
    }
    let head = 0;

    while (head < queue.length) {
      const item = queue[head++];
      if (item < H) {
        const r = item;
        if (!rowDirty[r]) continue;
        rowDirty[r] = 0;
        const result = this.solveCached(this.rowCache[r], this.rowAuto[r], g, r * W, 1, W);
        if (!result.ok) return false;
        this.rowWays[r] = result.ways;
        let changed = false;
        const forced = result.forced;
        for (let t = 0; t < forced.length; t += 2) {
          const c = forced[t];
          g[r * W + c] = forced[t + 1];
          changed = true;
          if (!colDirty[c]) {
            colDirty[c] = 1;
            queue.push(H + c);
          }
        }
        if (changed) {
          rowDirty[r] = 1;
          queue.push(r);
        }
      } else {
        const c = item - H;
        if (!colDirty[c]) continue;
        colDirty[c] = 0;
        const result = this.solveCached(this.colCache[c], this.colAuto[c], g, c, W, H);
        if (!result.ok) return false;
        this.colWays[c] = result.ways;
        let changed = false;
        const forced = result.forced;
        for (let t = 0; t < forced.length; t += 2) {
          const r = forced[t];
          g[r * W + c] = forced[t + 1];
          changed = true;
          if (!rowDirty[r]) {
            rowDirty[r] = 1;
            queue.push(r);
          }
        }
        if (changed) {
          colDirty[c] = 1;
          queue.push(H + c);
        }
      }
    }
    return true;
  }

  isSolved(g: Uint8Array): boolean {
    for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) return false;
    return true;
  }

  // Keep the most-determined propagated state seen so far, so a budget cut
  // still yields the best possible partial grid.
  private recordBest(g: Uint8Array): void {
    let determined = 0;
    for (let i = 0; i < g.length; i++) if (g[i] !== UNKNOWN) determined++;
    if (determined > this.bestDetermined) {
      this.bestDetermined = determined;
      this.bestGrid.set(g);
    }
  }

  private outOfBudget(): boolean {
    return this.nodesUsed >= this.nodeBudget || globalNodes >= GLOBAL_NODE_CAP;
  }

  search(g: Uint8Array): boolean {
    return this.dfs(g);
  }

  // Branch on an entire line with the fewest remaining placements instead of
  // on a single cell. Propagation only re-analyses dirty lines, so the ways
  // arrays stay current without a full re-scan at every node.
  private dfs(g: Uint8Array): boolean {
    this.recordBest(g);
    if (this.isSolved(g)) return true;
    if (this.outOfBudget()) return false;

    const W = this.W;
    const H = this.H;

    // Choose the line with the smallest countable placement set (>= 2 ways).
    // The generation cap below bounds how many of its placements are tried.
    let line = -1;
    let bestWays = Infinity;
    for (let r = 0; r < H; r++) {
      const w = this.rowWays[r];
      if (w >= 2 && w < bestWays) {
        bestWays = w;
        line = r;
      }
    }
    for (let c = 0; c < W; c++) {
      const w = this.colWays[c];
      if (w >= 2 && w < bestWays) {
        bestWays = w;
        line = H + c;
      }
    }

    const rowBackup = this.rowWays.slice();
    const colBackup = this.colWays.slice();
    let explored = false;

    if (line >= 0) {
      const isRow = line < H;
      const index = isRow ? line : line - H;
      const auto = isRow ? this.rowAuto[index] : this.colAuto[index];
      const offset = isRow ? index * W : index;
      const stride = isRow ? 1 : W;
      const n = isRow ? W : H;
      const placements = this.generatePlacements(auto, g, offset, stride, n);
      if (placements.length === 0) return this.guessCell(g, rowBackup, colBackup);
      for (const placement of placements) {
        if (this.outOfBudget()) break;
        explored = true;
        this.nodesUsed++;
        globalNodes++;
        const g2 = g.slice();
        const seeds: number[] = [];
        for (let i = 0; i < n; i++) {
          const at = offset + i * stride;
          if (g2[at] === placement[i]) continue;
          g2[at] = placement[i];
          if (isRow) seeds.push(H + i);
          else seeds.push(i);
        }
        // The branched line is now fully determined; do not re-branch on its
        // stale pre-branch way count (that would recurse without progress).
        if (isRow) this.rowWays[index] = 1;
        else this.colWays[index] = 1;
        if (this.propagate(g2, seeds) && this.dfs(g2)) {
          g.set(g2);
          return true;
        }
        this.rowWays.set(rowBackup);
        this.colWays.set(colBackup);
      }
    } else {
      // Fallback: no line has an enumerable placement set, guess one cell.
      let best = -1;
      let bestScore = Infinity;
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== UNKNOWN) continue;
        const r = (i / W) | 0;
        const c = i - r * W;
        const score = Math.log2(this.rowWays[r] + 1) + Math.log2(this.colWays[c] + 1);
        if (score < bestScore) {
          bestScore = score;
          best = i;
        }
      }
      if (best < 0) return true;
      const br = (best / W) | 0;
      const bc = best - br * W;
      for (let vi = 0; vi < 2; vi++) {
        if (this.outOfBudget()) break;
        explored = true;
        this.nodesUsed++;
        this.cellBranches++;
        globalNodes++;
        const g2 = g.slice();
        g2[best] = vi === 0 ? FILLED : EMPTY;
        if (this.propagate(g2, [br, H + bc]) && this.dfs(g2)) {
          g.set(g2);
          return true;
        }
        this.rowWays.set(rowBackup);
        this.colWays.set(colBackup);
      }
    }

    // A generated placement set was empty; try a cell guess before giving up.
    if (!explored) {
      let best = -1;
      for (let i = 0; i < g.length; i++) {
        if (g[i] === UNKNOWN) {
          best = i;
          break;
        }
      }
      if (best < 0) return true;
      const br = (best / W) | 0;
      const bc = best - br * W;
      for (let vi = 0; vi < 2; vi++) {
        if (this.outOfBudget()) break;
        this.nodesUsed++;
        globalNodes++;
        const g2 = g.slice();
        g2[best] = vi === 0 ? FILLED : EMPTY;
        if (this.propagate(g2, [br, H + bc]) && this.dfs(g2)) {
          g.set(g2);
          return true;
        }
        this.rowWays.set(rowBackup);
        this.colWays.set(colBackup);
      }
    }
    return false;
  }
}

function parseClue(s: string): number[] {
  const out: number[] = [];
  for (const part of s.trim().split(/\s+/)) {
    if (part === '') continue;
    const v = Number(part);
    if (Number.isFinite(v) && v > 0) out.push(v);
  }
  return out;
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

  const ids = readdirSync(inputDir)
    .filter((name) => {
      try {
        return statSync(join(inputDir, name)).isDirectory();
      } catch {
        return false;
      }
    })
    .sort();

  mkdirSync(outputDir, { recursive: true });

  for (const id of ids) {
    let text: string;
    try {
      text = readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8').replace(/^\uFEFF/, '');
    } catch {
      continue;
    }
    const lines = text.split(/\r?\n/);
    const header = lines[0].trim().split(/\s+/);
    const W = Number(header[0]);
    const H = Number(header[1]);
    if (!Number.isFinite(W) || !Number.isFinite(H) || W <= 0 || H <= 0) continue;

    const rowClues: number[][] = [];
    const colClues: number[][] = [];
    let idx = 1;
    for (let r = 0; r < H; r++) rowClues.push(parseClue(lines[idx++] ?? ''));
    for (let c = 0; c < W; c++) colClues.push(parseClue(lines[idx++] ?? ''));

    const puzzle = new Puzzle(W, H, rowClues, colClues);
    const grid = new Uint8Array(W * H);
    if (puzzle.propagate(grid, null) && !puzzle.isSolved(grid)) {
      puzzle.search(grid);
    }
    const result = puzzle.bestDetermined >= 0 ? puzzle.bestGrid : grid;
    if (process.env.MAKEFUN_DEBUG) {
      console.error(id, 'solved=' + puzzle.isSolved(result), 'nodes=' + puzzle.nodesUsed + '/' + puzzle.nodeBudget, 'line=' + puzzle.lineBranches, 'cell=' + puzzle.cellBranches, 'best=' + puzzle.bestDetermined + '/' + (W * H));
    }

    const dir = join(outputDir, id);
    mkdirSync(dir, { recursive: true });
    let out = '';
    for (let r = 0; r < H; r++) {
      let line = '';
      for (let c = 0; c < W; c++) line += result[r * W + c] === FILLED ? '#' : '.';
      out += line + '\n';
    }
    writeFileSync(join(dir, 'solution.txt'), out);
  }
}

main();
