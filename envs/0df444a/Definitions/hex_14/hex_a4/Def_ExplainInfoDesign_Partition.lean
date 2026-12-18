-- Prove2me | Definitions.hex_14.hex_a4.Def_ExplainInfoDesign_Partition
-- name    : ExplainInfoDesign_Partition
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:39.011519+00:00
-- url     : https://prove2.me/theorems/14a45055-e428-521b-8a5e-ccd17cec1f90
-- title:
--   The Partition problem and the reduction set X of Section 5.1
-- statement:
--   **Definition 5.1** (p. 23). Given positive integers $c\in\mathbb Z^n_{>0}$, Partition asks whether some $b\in\{-1,+1\}^n$ has $\sum_ib_ic_i=0$.
--
--   **The reduction** (pp. 23-24). With $d=1/2^{n+1}$ and $T=1+\sum_ic_i$,
--   $$X=\{d\}\cup\Big\{d\big(3\cdot2^{j-1}-\tfrac{c_j}{2T}\big):j\in[n]\Big\}\cup\Big\{d\big(3\cdot2^{j-1}+\tfrac{c_j}{2T}\big):j\in[n]\Big\}\subseteq\mathbb Q,$$
--   listed as $d$ followed by the two points of each $j$; the binary-valued interim utility is $u=\mathbf 1_X$. (For $c=(1,2,3)$ this gives $X=\{14,41,43,82,86,165,171\}/224$, as in Figure 5.)
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Definition 5.1 and Section 5.1, pp. 23-24 (PDF 24-25)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

/-- The Partition problem (Definition 5.1, p. 23): the instance `c = (c_1, …, c_n)` (a list of
positive integers) is a YES instance iff there is `b ∈ {-1, +1}^n` with `Σ_i b_i c_i = 0`. -/
def IsPartitionYes (c : List ℕ) : Prop :=
  ∃ b : Fin c.length → ℤ, (∀ i, b i = 1 ∨ b i = -1) ∧ ∑ i, b i * (c.get i : ℤ) = 0

/-- The set `X` of the reduction of Section 5.1 (pp. 23-24): with `d = 1/2^{n+1}` and
`T = 1 + Σ_i c_i`,
`X = {d} ∪ {d(3·2^{j-1} - c_j/(2T)) : j ∈ [n]} ∪ {d(3·2^{j-1} + c_j/(2T)) : j ∈ [n]} ⊆ ℚ`,
listed as `d` followed by the two points of each `j` (`j` is 0-based here, so `2^{j-1}` is
`2^j`). -/
def reductionSet (c : List ℕ) : List ℚ :=
  let d : ℚ := 1 / 2 ^ (c.length + 1)
  let T : ℚ := 1 + (c.sum : ℚ)
  d :: (List.finRange c.length).flatMap (fun j : Fin c.length =>
    [d * (3 * 2 ^ (j : ℕ) - (c.get j : ℚ) / (2 * T)),
     d * (3 * 2 ^ (j : ℕ) + (c.get j : ℚ) / (2 * T))])

/-- The binary-valued interim utility `u(x) = 1{x ∈ X}` of a finite set `X ⊆ ℚ` (p. 24). -/
noncomputable def binUtil (X : List ℚ) : ℝ → ℝ :=
  Set.indicator {x : ℝ | ∃ q ∈ X, (q : ℝ) = x} 1

end ExplainInfoDesign


