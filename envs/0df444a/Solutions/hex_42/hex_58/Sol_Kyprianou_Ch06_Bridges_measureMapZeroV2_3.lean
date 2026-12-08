-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.measureMapZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:23.296485+00:00
-- url     : https://prove2.me/submissions/76cb0ae8-b85a-4814-88f4-f85df349e159

import Mathlib.MeasureTheory.Measure.Map
set_option autoImplicit false
open MeasureTheory
theorem solution
    (α β : Type) [MeasurableSpace α] [MeasurableSpace β] (f : α → β) :
    Measure.map f (0 : Measure α) = 0 := by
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
