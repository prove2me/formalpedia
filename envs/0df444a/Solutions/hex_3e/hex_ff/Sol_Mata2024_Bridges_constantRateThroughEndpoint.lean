-- Prove2me | solution 1 for Mata2024.Bridges.constantRateThroughEndpoint
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:37:34.530717+00:00
-- url     : https://prove2.me/submissions/b422f0fe-1380-40af-b3f1-ff4d5f95bbdc

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (q : ℝ → ℝ) (r T : ℝ) (hT : 0 ≤ T)
    (hq : ∀ s ∈ Ico (0:ℝ) T, q s = r) :
    (∫ s in (0:ℝ)..T,q s) = r*T := by
  rw [intervalIntegral.integral_of_le hT]
  have : ∫ x in Ioc (0:ℝ) T, q x = ∫ x in Ioc (0:ℝ) T, r := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => hq x ⟨hx.1.le, hx.2⟩
  rw [this]
  simp [hT, mul_comm]
