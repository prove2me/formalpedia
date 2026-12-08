-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.measureRestrictUnivFixV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:08.229713+00:00
-- url     : https://prove2.me/submissions/2fb6f490-b251-438d-a3f8-b41decd5a860

import Mathlib.MeasureTheory.Measure.Restrict
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : Measure.restrict μ Set.univ = μ := by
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
