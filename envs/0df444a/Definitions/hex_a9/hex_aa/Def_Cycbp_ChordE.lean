-- Prove2me | Definitions.hex_a9.hex_aa.Def_Cycbp_ChordE
-- name    : Cycbp_ChordE
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:53:49.834603+00:00
-- url     : https://prove2.me/theorems/a9aa02a6-0a1e-5616-8dbc-7550429b5e69
-- title:
--   The near-clique invariant $\mathrm{Cl}(i)$ for the process on $J(k,j)$
-- statement:
--   This bundle defines the near-clique invariant used for even chord positions $j$ in the analysis of the $C_k$-process on the cycle-plus-chord graph $J(k,j)$.
--
--   **The predicate.** For natural numbers $j,i$ and integers $x,y$ (representatives of cycle vertices $c_x,c_y$), `Cl j i x y` holds iff both lie in the arc $I_i=[-i,\,j+i]$, $x\neq y$, and $\{x,y\}$ is not one of the four pairs joining $\{-i,-i+1\}$ to $\{j+i-1,\,j+i\}$:
--   $$\mathrm{Cl}(i)=\bigl\{\{x,y\}\subseteq[-i,j+i] : x\ne y\bigr\}\setminus\bigl\{\{x,y\} : x\in\{-i,-i+1\},\ y\in\{j+i-1,j+i\}\bigr\}.$$
--
--   **The invariant.** For $k>0$, `HoldsCl k j i hk` states that every pair satisfying `Cl j i` is an edge of $J_i$, the graph after $i$ rounds of the $C_k$-process started at $J(k,j)$:
--   $$\forall x,y\in\mathbb Z:\ \mathrm{Cl}_{j,i}(x,y)\ \Longrightarrow\ c_x c_y\in E(J_i),$$
--   where $c_x$ denotes $x \bmod k$ in `Fin k`.
--
--   According to the module header, this invariant drives the round-by-round argument (round 1, steps E and F) for even $j$ and the case $J(k,2)$ of the chord theorem.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase

namespace Cycbp

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

open SimpleGraph

variable {k : ℕ}

/-! ## Round 1 -/

/-! ## The near-clique invariant Cl(i) (`j` even) -/

/-- `Cl(i)`: every pair of the arc `I_i = [-i, j+i]`, except the four pairs between `{-i, -i+1}`
and `{j+i-1, j+i}`. (As a predicate on representatives.) -/
def Cl (j i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ j + i ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i ∧ x ≠ y ∧
  ¬ ((x = -i ∨ x = -i + 1) ∧ (y = j + i - 1 ∨ y = j + i)) ∧
  ¬ ((y = -i ∨ y = -i + 1) ∧ (x = j + i - 1 ∨ x = j + i))

/-- The pairs of `Cl(i)` are edges of `J_i`. -/
def HoldsCl (k j i : ℕ) (hk : 0 < k) : Prop := ∀ x y, Cl j i x y → (JJ k j i).Adj (cv hk x) (cv hk y)

/-! ## Step E: from Cl(i) with |Y_i| ≥ 2 (`N = j + 2i + 1`, `y_t = c_{t-i}`) -/

/-! ## Step F: from Cl(i₁), where the arc is everything, to K_k -/

/-! ## The chain of Cl's, and J(k,2) -/

end Cycbp


