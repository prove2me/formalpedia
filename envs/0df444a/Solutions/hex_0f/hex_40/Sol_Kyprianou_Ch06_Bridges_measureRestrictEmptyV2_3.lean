-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.measureRestrictEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:58.829123+00:00
-- url     : https://prove2.me/submissions/d1118457-8f8b-4404-92d6-ed0201bc517a

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : μ.restrict ∅ = 0 := by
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
