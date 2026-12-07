-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.restrictEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:01.540582+00:00
-- url     : https://prove2.me/submissions/900f47bf-b889-4b64-99b2-4dde08d0837c

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : MeasureTheory.Measure.restrict μ ∅ = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
