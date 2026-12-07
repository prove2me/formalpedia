-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.measureRestrictUnivFixV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:17.433645+00:00
-- url     : https://prove2.me/submissions/9c86854d-4e46-4cd3-bcd5-f85ae596c590

import Mathlib.MeasureTheory.Measure.Restrict
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : Measure.restrict μ Set.univ = μ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
