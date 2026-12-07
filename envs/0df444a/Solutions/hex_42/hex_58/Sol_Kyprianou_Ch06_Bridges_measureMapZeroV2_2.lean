-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.measureMapZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:51.555575+00:00
-- url     : https://prove2.me/submissions/11e16649-50de-4839-8069-f4f3f80bab8d

import Mathlib.MeasureTheory.Measure.Map
set_option autoImplicit false
open MeasureTheory
theorem solution
    (α β : Type) [MeasurableSpace α] [MeasurableSpace β] (f : α → β) :
    Measure.map f (0 : Measure α) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
