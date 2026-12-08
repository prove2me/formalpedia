-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftAddLeftCommV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:32.970767+00:00
-- url     : https://prove2.me/submissions/8f9ddddf-3b5d-456e-b40d-af08aff0b821

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a b c : NNReal) : a + (b + c) = b + (a + c) := by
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
