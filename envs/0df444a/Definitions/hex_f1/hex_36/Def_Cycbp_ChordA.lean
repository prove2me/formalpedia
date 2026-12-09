-- Prove2me | Definitions.hex_f1.hex_36.Def_Cycbp_ChordA
-- name    : Cycbp_ChordA
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:54:04.797073+00:00
-- url     : https://prove2.me/theorems/f1364fdd-1dae-5c6a-b451-9c38f31b96ff
-- title:
--   The invariants $\mathrm{Arc}(i)$ and $\mathrm{Last}$ for odd chord positions in $J(k,j)$
-- statement:
--   This bundle defines two edge invariants for the $C_k$-process on the cycle-plus-chord graph $J(k,j)$ when $j$ is odd. Cycle vertices are written $c_x$ with $x\in\mathbb Z$ read modulo $k$, the arc in round $i$ is $I_i=[-i,\,j+i]$, and a pair $c_xc_y$ is called bichromatic when $x+y$ is odd.
--
--   1. **`Arc j i x y`** (written BA$(i)$ in the docstring; intended for $j$ odd and $i\ge (j-1)/2$): $x,y\in I_i$, $x+y$ is odd, and $\{x,y\}$ is none of the pairs
--   $$\{-i,\,j+i\},\qquad \{-i+1,\,j+i-1\},\qquad \{i-1,\,j-i+1\}\ \text{(this one excluded only when } 2i+1=j).$$
--   `HoldsArc k j i hk` states that every such pair is an edge of $J_i$ (the graph after $i$ rounds started at $J(k,j)$).
--
--   2. **`LastP j i x y`** (intended for $j$ odd with $j+2i+2=k$, so that $u=c_{j+i+1}$ is the only vertex outside $I_i$): either $x,y\in I_i$ with $x+y$ odd and $\{x,y\}\neq\{-i,\,j+i\}$, or one of $x,y$ equals $j+i+1$ and the other lies in $I_i$. `HoldsLast k j i r hk` states that all these pairs are edges of $J_r$; it is used with $r=i+1$.
--
--   In both invariants the pairs are given by integer representatives and mapped to `Fin k` by reduction modulo $k$.
--
--   According to the module header, these invariants carry the odd-$j$ chain of steps (step A, then the last step L) of the chord theorem, including the case $J(k,3)$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_a9.hex_aa.Def_Cycbp_ChordE

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

variable {k : ℕ}

/-- `Arc(i)` (paper: BA(i)), `j` odd, `i ≥ i₀ = (j-1)/2`: the bichromatic pairs of `I_i = [-i, j+i]`,
except `c_{-i} c_{j+i}`, `c_{-i+1} c_{j+i-1}` and, for `i = i₀` only, `c_{i₀-1} c_{j-i₀+1}`. -/
def Arc (j i : ℕ) (x y : ℤ) : Prop :=
  -(i : ℤ) ≤ x ∧ x ≤ j + i ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i ∧ (x + y) % 2 = 1 ∧
  ¬ (x = -i ∧ y = j + i) ∧ ¬ (y = -i ∧ x = j + i) ∧
  ¬ (x = -i + 1 ∧ y = j + i - 1) ∧ ¬ (y = -i + 1 ∧ x = j + i - 1) ∧
  ¬ (2 * i + 1 = j ∧ x = (i : ℤ) - 1 ∧ y = (j : ℤ) - i + 1) ∧
  ¬ (2 * i + 1 = j ∧ y = (i : ℤ) - 1 ∧ x = (j : ℤ) - i + 1)

def HoldsArc (k j i : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, Arc j i x y → (JJ k j i).Adj (cv hk x) (cv hk y)

/-! ## Step A -/

/-! ## Last and step L -/

/-- `Last` (`j` odd, `j + 2i + 2 = k`, `u = c_{j+i+1}` the only vertex outside `I_i`): every
bichromatic pair of `I_i` except `c_{-i} c_{j+i}`, and every pair `u v`. -/
def LastP (j i : ℕ) (x y : ℤ) : Prop :=
  (-(i : ℤ) ≤ x ∧ x ≤ j + i ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i ∧ (x + y) % 2 = 1 ∧
    ¬ (x = -i ∧ y = j + i) ∧ ¬ (y = -i ∧ x = j + i)) ∨
  (x = j + i + 1 ∧ -(i : ℤ) ≤ y ∧ y ≤ j + i) ∨ (y = j + i + 1 ∧ -(i : ℤ) ≤ x ∧ x ≤ j + i)

/-- `Last` with arc index `i`, as edges of `J_r` (it is used with `r = i + 1`). -/
def HoldsLast (k j i r : ℕ) (hk : 0 < k) : Prop :=
  ∀ x y, LastP j i x y → (JJ k j r).Adj (cv hk x) (cv hk y)

/-! ## The odd chain and J(k,3) -/

end Cycbp


