-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureRestrictLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:22:58.828124+00:00
-- url     : https://prove2.me/submissions/2cfca872-9313-4d1d-b888-7cdbe02c2e27

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (S : Set α) : MeasureTheory.Measure.restrict μ S ≤ μ := by
  exact MeasureTheory.Measure.restrict_le_self
