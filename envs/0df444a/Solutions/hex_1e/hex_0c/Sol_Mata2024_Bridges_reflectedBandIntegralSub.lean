-- Prove2me | solution 1 for Mata2024.Bridges.reflectedBandIntegralSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:31:16.142073+00:00
-- url     : https://prove2.me/submissions/479d93dd-e6e9-468d-837d-24e1cb780d7a

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution (b : ℝ) (hb : 0<b) (f : ℝ→ℝ) :
    (∫ y in Ioo (0:ℝ) b,f (b-y))=∫ y in Ioo (0:ℝ) b,f y := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := b) f b
  simp only [sub_self, sub_zero] at h
  rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
  exact h
