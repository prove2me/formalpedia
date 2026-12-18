-- Prove2me | Definitions.hex_b5.hex_50.Def_SimpleDynMech_CutMixture
-- name    : SimpleDynMech_CutMixture
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T22:21:22.888332+00:00
-- url     : https://prove2.me/theorems/b550a21b-d1b7-5586-964d-c8851aa83da3
-- title:
--   Finite mixtures of binary cutoff allocations
-- statement:
--   A rule on the unit interval is a mixture of $n$ cutoffs if
--   $$r(v)=\sum_{i=1}^n w_i h_i(v),\qquad w_i\ge0,\quad\sum_iw_i=1,$$
--   where each $h_i$ is the indicator of an upper interval and may either include or exclude its threshold. This is the normalized combination in the proof of the sparsity lemma.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, proof of Lemma 4, p. 16, convex combinations of single-step functions.

import Definitions.hex_f7.hex_21.Def_SimpleDynMech_StepFunctions
import Definitions.hex_4c.hex_f6.Def_SimpleDynMech_AllocationTotals

namespace SimpleDynMech
open Set

/-- A convex combination of n binary cutoff rules, with the decision at each cutoff
included in the rule. Zero weights and the identically zero cutoff are allowed. -/
def CutMixture (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ (a : Fin n → ℝ) (b : Fin n → Bool) (w : Fin n → ℝ),
    (∀ i, a i ∈ Icc (0:ℝ) 1) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ x ∈ Icc (0:ℝ) 1, f x = ∑ i, w i * singleStep (a i) (b i) x

end SimpleDynMech


