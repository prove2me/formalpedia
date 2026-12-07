-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.measureRestrictEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:41.60862+00:00
-- url     : https://prove2.me/submissions/474eccfe-21fb-49e1-9448-424aa4e5eaff

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : μ.restrict ∅ = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
