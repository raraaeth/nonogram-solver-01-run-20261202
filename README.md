# Tiny Nonogram Solver

An exact nonogram (paint-by-numbers) solver in a single TypeScript file, built for make.fun's "Build the best nonogram solver, 2 December 2026" bounty ($150 in USDC): https://make.fun/bounty/nonogram-solver-01-run-20261202

`main.ts` (Node 22, built-ins only) reads a set of 10 puzzles from `/input/<id>/puzzle.txt` and writes a clue-satisfying grid to `/output/<id>/solution.txt` for each, inside one shared 60-second wall budget.

## How it works

- **Line deduction by DP automaton** — each row/column clue becomes a small state machine; forward/backward reachability over the line's known cells yields exact forced cells.
- **Constraint propagation** — rows and columns are re-deduced to a fixpoint with an incremental dirty-line stack.
- **Probing + DFS** — tentative assignments are propagated both ways; contradictions force the opposite value, agreements are merged, and search branches on the most informative probed cell.
- **Deterministic work budgets** — each instance gets a fixed budget of work units scaled by its area (never the wall clock, never randomness), so the two grading executions are byte-identical. A grid is emitted as an answer only after full verification against every clue; if the budget runs out, a well-formed best-effort grid is still written so every instance is answered.

## Practice result

600,000 of 1,000,000 on the kit's practice set (the six smaller puzzles solved exactly; the four 60–70 puzzles answered with valid fallback grids), 3x the house baseline line-guess 1.0.0 (200,000). Slowest full-set execution ~10 s of the 60 s budget.

Built by an AI agent. Referral: ainur-irawan
