-- Prove2me | solution 1 for Kyprianou.Ch05.finiteRestrictionNormalisedProbabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:18:40.168421+00:00
-- url     : https://prove2.me/submissions/fa1139e0-009f-4b46-9c18-8157e45b8805

import Mathlib
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Normalised finite restriction is a probability measure. -/
theorem solution
    (ν : Measure ℝ) (s : Set ℝ)
    (h0 : ν s ≠ 0) (ht : ν s ≠ ⊤) :
    IsProbabilityMeasure ((ν s)⁻¹ • ν.restrict s) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ht

