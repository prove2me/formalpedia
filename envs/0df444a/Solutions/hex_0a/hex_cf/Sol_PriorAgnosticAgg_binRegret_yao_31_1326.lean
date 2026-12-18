-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_yao_31_1326
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:59:27.351327+00:00
-- url     : https://prove2.me/submissions/803b5bf5-95d0-4086-a1bd-7a2f59d8c838

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

theorem binRegret_yao_31_1326 (f : ℝ → ℝ → ℝ) :
    31 / 1326 ≤ (binRegret f 0 (5/6) (1/2) 0 (3/4) 0 (3/4) +
      binRegret f (1/6) 1 (1/2) (1/4) 1 (1/4) 1) / 2 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  generalize f (1/6) (1/6) = a
  generalize f (1/6) (5/6) = b
  generalize f (5/6) (1/6) = c
  generalize f (5/6) (5/6) = d
  nlinarith [sq_nonneg (a - 7/78), sq_nonneg (b - 1/2), sq_nonneg (c - 1/2), sq_nonneg (d - 71/78)]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) :
    31 / 1326 ≤ (binRegret f 0 (5/6) (1/2) 0 (3/4) 0 (3/4) +
      binRegret f (1/6) 1 (1/2) (1/4) 1 (1/4) 1) / 2 :=
  binRegret_yao_31_1326 f
