# Nonogram Solver

A nonogram (paint-by-numbers) solver written in TypeScript for Node 22, using DP-based line analysis, constraint propagation, and depth-first search.

Run locally with `node main.ts` (Node 22 strips TypeScript types natively). Set `MAKEFUN_INPUT_DIR` to the directory holding instance folders such as `i001` (each with a `puzzle.txt`) and `MAKEFUN_OUTPUT_DIR` to where `<id>/solution.txt` files should be written; both default to `/input` and `/output`. It is MIT licensed.
