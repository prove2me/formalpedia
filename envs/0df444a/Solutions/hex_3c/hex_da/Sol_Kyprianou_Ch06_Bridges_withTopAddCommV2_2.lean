-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopAddCommV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:30.669953+00:00
-- url     : https://prove2.me/submissions/109304bf-dba5-43d8-a438-453f065b9745

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution (a b : WithTop NNReal) : a + b = b + a := by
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
