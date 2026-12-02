-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureMapZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:09:17.519793+00:00
-- url     : https://prove2.me/submissions/43c1da46-b069-44b3-b0a4-252f39ca930a

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α β : Type) [MeasurableSpace α] [MeasurableSpace β] (f : α → β) :
    Measure.map f (0 : Measure α) = 0 := by
  simp
