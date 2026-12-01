-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureRestrictUnivFixV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:11:27.607396+00:00
-- url     : https://prove2.me/submissions/9630955a-f1d7-4b51-b7ba-00d47ae41f9d

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : Measure.restrict μ Set.univ = μ := by
  simp
