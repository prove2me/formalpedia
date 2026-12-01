-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.restrictEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:21:24.592446+00:00
-- url     : https://prove2.me/submissions/1a041e78-cef9-4158-8297-e4c24468cfd3

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : μ.restrict ∅ = 0 := by
  simp
