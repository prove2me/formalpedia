-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.restrictRestrictV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:26:39.57437+00:00
-- url     : https://prove2.me/submissions/97af25f2-a78d-49d8-9ad3-2a2100529164

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) (S T : Set α) (hT : MeasurableSet T) : (μ.restrict S).restrict T = μ.restrict (T ∩ S) := by
  exact Measure.restrict_restrict hT
