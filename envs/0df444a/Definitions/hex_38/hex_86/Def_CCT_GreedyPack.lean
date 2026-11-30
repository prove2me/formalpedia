-- Prove2me | Definitions.hex_38.hex_86.Def_CCT_GreedyPack
-- name    : CCT_GreedyPack
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:52:18.732302+00:00
-- url     : https://prove2.me/theorems/3886b709-ecd4-4964-9b05-7931a1ea622e
-- title:
--   Greedy two-resource block packing of oracle calls
-- statement:
--   Greedy packing of a sequence of items into consecutive blocks under two resource limits.
--
--   Each item $x$ carries two sizes $s_1(x), s_2(x)\in\mathbb N$ (in the application: the vertex and arc counts of a flow query). Given limits $n_B$ and $m_B$, scan the items in order and append each to the current block; the block is closed, including the current item, as soon as its cumulative first size reaches $n_B$ or its cumulative second size reaches $m_B$. A final partial block is closed at the end of the list. The result $\mathrm{pack}(s,n_B,m_B,x_1\dots x_k)$ is the list of blocks.
--
--   This is the block-closing rule of Section 4.1 of the source, used to group the independent minimum-cut queries of one recursion depth into joint oracle calls with $O(n)$ vertices and $O(m+n)$ arcs each.
--
--   **Formalization Note** `packGo` carries the current block in reverse order together with its two running totals.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource), Section 4.1 'Counting full-size oracle calls', paragraph 'Process each recursive depth before starting the next ... Close a block of queries whenever its cumulative normalized size first reaches n, also closing a final partial block at the end of the depth.'

import Mathlib.Data.List.Basic

namespace ChenCapacityTerminals.Exact.Pack

/-- Greedy block packing with two resource limits: scan the items in order, adding each to the
current block; close the block (including the current item) as soon as its cumulative first
size reaches `nB` or its cumulative second size reaches `mB`; a final partial block is closed at
the end. `cur` is the current block in reverse, `a`, `b` its running totals. -/
def packGo {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ) : List α → List α → ℕ → ℕ → List (List α)
  | [], cur, _, _ => if cur = [] then [] else [cur.reverse]
  | x :: xs, cur, a, b =>
    if nB ≤ a + (sz x).1 ∨ mB ≤ b + (sz x).2 then (x :: cur).reverse :: packGo sz nB mB xs [] 0 0
    else packGo sz nB mB xs (x :: cur) (a + (sz x).1) (b + (sz x).2)

/-- The greedy packing of the list `xs` into blocks. -/
def pack {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ) (xs : List α) : List (List α) :=
  packGo sz nB mB xs [] 0 0

end ChenCapacityTerminals.Exact.Pack


