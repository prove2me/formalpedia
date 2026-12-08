-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.restrictEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:25.535325+00:00
-- url     : https://prove2.me/submissions/faa743ce-356e-49b3-86a1-6f413fd6ed76

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : MeasureTheory.Measure.restrict μ ∅ = 0 := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
