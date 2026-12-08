-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftAddRightCommV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:32.934265+00:00
-- url     : https://prove2.me/submissions/3b1546f8-93ab-4623-828f-6af057177c18

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a b c : NNReal) : (a + b) + c = (a + c) + b := by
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
