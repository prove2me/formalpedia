-- Prove2me | solution 1 for Kyprianou.Ch05.expectedOccupationBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:44:28.823971+00:00
-- url     : https://prove2.me/submissions/83d8ce4d-9ef2-4316-bf1b-c4d3c60360c1

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
/-- Expected occupation bound. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (occupation : Omega → ENNReal)
    (d a b : Real) (h : ∀ᵐ w ∂P, occupation w ≤ ENNReal.ofReal ((b-a)/d)) :
    (∫⁻ w, occupation w ∂P) ≤ ENNReal.ofReal ((b-a)/d) := by
  calc
    (∫⁻ w, occupation w ∂P) ≤ ∫⁻ _ : Omega, ENNReal.ofReal ((b-a)/d) ∂P :=
      lintegral_mono_ae h
    _ = ENNReal.ofReal ((b-a)/d) := by rw [lintegral_const,measure_univ,mul_one]
