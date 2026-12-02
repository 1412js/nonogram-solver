// Local integration test: generates three puzzles from fixed grids, runs the
// solver as a child process, and checks each solution against its own clues.
// This file intentionally does not import any main.ts internals.

import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { spawnSync } from 'node:child_process';

const here = dirname(fileURLToPath(import.meta.url));
const mainPath = join(here, 'main.ts');
const root = mkdtempSync(join(tmpdir(), 'nonogram-test-'));
const inputDir = join(root, 'in');
const outputDir = join(root, 'out');

function makeGrid(W, H, seed, density) {
  let s = seed >>> 0;
  const grid = [];
  for (let r = 0; r < H; r++) {
    const row = [];
    for (let c = 0; c < W; c++) {
      s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
      row.push(s / 4294967296 < density ? 1 : 0);
    }
    grid.push(row);
  }
  return grid;
}

function cluesForLine(cells) {
  const out = [];
  let run = 0;
  for (const v of cells) {
    if (v === 1) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out.length > 0 ? out : [0];
}

function clueStrings(grid) {
  const H = grid.length;
  const W = grid[0].length;
  const rows = grid.map((row) => cluesForLine(row).join(' '));
  const cols = [];
  for (let c = 0; c < W; c++) {
    const col = [];
    for (let r = 0; r < H; r++) col.push(grid[r][c]);
    cols.push(cluesForLine(col).join(' '));
  }
  return { rows, cols };
}

function puzzleText(grid) {
  const H = grid.length;
  const W = grid[0].length;
  const { rows, cols } = clueStrings(grid);
  return [`${W} ${H}`, ...rows, ...cols].join('\n') + '\n';
}

const specs = [
  { id: 'i001', W: 5, H: 5, seed: 12345, density: 0.55 },
  { id: 'i002', W: 10, H: 10, seed: 67890, density: 0.58 },
  { id: 'i003', W: 15, H: 15, seed: 24680, density: 0.52 },
];

for (const spec of specs) {
  const dir = join(inputDir, spec.id);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, 'puzzle.txt'), puzzleText(makeGrid(spec.W, spec.H, spec.seed, spec.density)));
}

const result = spawnSync(process.execPath, [mainPath], {
  env: { ...process.env, MAKEFUN_INPUT_DIR: inputDir, MAKEFUN_OUTPUT_DIR: outputDir },
  encoding: 'utf8',
});
if (result.status !== 0) {
  process.stderr.write(`solver exited with status ${result.status}\n${result.stderr}\n`);
  process.exit(1);
}

let failures = 0;
for (const spec of specs) {
  let ok = true;
  let detail = '';
  try {
    const expected = clueStrings(makeGrid(spec.W, spec.H, spec.seed, spec.density));
    const text = readFileSync(join(outputDir, spec.id, 'solution.txt'), 'utf8');
    const lines = text.split('\n');
    if (lines[lines.length - 1] === '') lines.pop();
    if (lines.length !== spec.H) {
      ok = false;
      detail = `expected ${spec.H} lines, got ${lines.length}`;
    } else {
      const solution = [];
      for (let r = 0; r < spec.H && ok; r++) {
        const line = lines[r];
        if (line.length !== spec.W || !/^[.#]+$/.test(line)) {
          ok = false;
          detail = `line ${r + 1} has bad length or characters`;
          break;
        }
        solution.push([...line].map((ch) => (ch === '#' ? 1 : 0)));
      }
      if (ok) {
        const actual = clueStrings(solution);
        for (let i = 0; i < spec.H; i++) {
          if (actual.rows[i] !== expected.rows[i]) {
            ok = false;
            detail = `row ${i + 1} clue mismatch: ${actual.rows[i]} != ${expected.rows[i]}`;
            break;
          }
        }
        for (let i = 0; i < spec.W && ok; i++) {
          if (actual.cols[i] !== expected.cols[i]) {
            ok = false;
            detail = `column ${i + 1} clue mismatch: ${actual.cols[i]} != ${expected.cols[i]}`;
            break;
          }
        }
      }
    }
  } catch (err) {
    ok = false;
    detail = String(err);
  }
  console.log(`${spec.id} (${spec.W}x${spec.H}): ${ok ? 'PASS' : `FAIL — ${detail}`}`);
  if (!ok) failures++;
}

rmSync(root, { recursive: true, force: true });
if (failures > 0) process.exit(1);
