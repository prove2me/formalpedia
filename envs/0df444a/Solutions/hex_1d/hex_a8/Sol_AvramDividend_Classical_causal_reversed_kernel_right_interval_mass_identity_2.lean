-- Prove2me | solution 2 for AvramDividend.Classical.causal_reversed_kernel_right_interval_mass_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:29.711903+00:00
-- url     : https://prove2.me/submissions/41b85176-ea7f-44ba-814e-40cb38ceff60

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
theorem solution
    (κ : ℝ → ℝ) (x u : ℝ) :
    (∫ s in u..x, κ (x - s)) =
      ∫ t in (0 : ℝ)..(x - u), κ t := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
