-- Prove2me | solution 1 for FoundationsML.ModelSelection.integral_le_integral_rpow_one_div
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:53:50.798058+00:00
-- url     : https://prove2.me/submissions/991fddbb-d17a-4a5b-8de6-97f439febd9e

import Mathlib

open MeasureTheory Set

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (f : X → ℝ) (s : ℝ) (hs : 1 ≤ s) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f DX)
    (hfsi : Integrable (fun x => f x ^ s) DX) :
    ∫ x, f x ∂DX ≤ (∫ x, f x ^ s ∂DX) ^ (1 / s) := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hJ : (∫ x, f x ∂DX) ^ s ≤ ∫ x, f x ^ s ∂DX :=
    (convexOn_rpow hs).map_integral_le
      (Real.continuous_rpow_const hs0.le).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun x => hf0 x) hfi hfsi
  have hI : 0 ≤ ∫ x, f x ∂DX := integral_nonneg hf0
  calc ∫ x, f x ∂DX = ((∫ x, f x ∂DX) ^ s) ^ (1 / s) := by
        rw [← Real.rpow_mul hI, mul_one_div_cancel hs0.ne', Real.rpow_one]
    _ ≤ (∫ x, f x ^ s ∂DX) ^ (1 / s) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hI _) hJ (by positivity)
