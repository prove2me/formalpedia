-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.zeroMulDiscountZero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.017722+00:00
-- url     : https://prove2.me/submissions/686546c1-858e-4753-a640-b6528496f22c

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : 0 * a = 0 := by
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
