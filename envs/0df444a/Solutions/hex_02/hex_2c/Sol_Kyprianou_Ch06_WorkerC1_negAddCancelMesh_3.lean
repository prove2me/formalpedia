-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.negAddCancelMesh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.347351+00:00
-- url     : https://prove2.me/submissions/721dfc00-6fc2-4fa5-9544-8104d2cf79ae

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : -a + a = 0 := by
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
