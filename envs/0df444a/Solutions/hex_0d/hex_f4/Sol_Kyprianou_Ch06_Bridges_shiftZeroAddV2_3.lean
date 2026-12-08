-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftZeroAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:07.896319+00:00
-- url     : https://prove2.me/submissions/9b10b9a1-b4c1-4f62-9fc9-c4b88b5a5e21

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : 0 + s = s := by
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
