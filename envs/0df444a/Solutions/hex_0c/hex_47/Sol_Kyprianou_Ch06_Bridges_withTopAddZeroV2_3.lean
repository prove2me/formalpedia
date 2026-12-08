-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:06.45648+00:00
-- url     : https://prove2.me/submissions/c775f225-5630-45c3-82ae-04c712725932

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution (a : WithTop NNReal) : a + 0 = a := by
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
