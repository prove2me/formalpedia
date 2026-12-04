-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_integralExp
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-04T07:44:06.29592+00:00
-- url     : https://prove2.me/submissions/f9cdb660-a30e-44ac-b6f1-dfc787051fb9

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ (c : ℝ), 0 < c → (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * c)) = 1 / c := by
  intro c hc
  have h : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s * c))
      = ∫ s in Set.Ioi (0 : ℝ), Real.exp ((-c) * s) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    ring_nf
  rw [h, integral_exp_mul_Ioi (show (-c) < 0 by linarith) (0 : ℝ), mul_zero, Real.exp_zero]
  field_simp
