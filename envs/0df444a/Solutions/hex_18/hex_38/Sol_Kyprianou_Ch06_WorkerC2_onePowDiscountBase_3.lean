-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC2.onePowDiscountBase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:04.736487+00:00
-- url     : https://prove2.me/submissions/e33eb963-d4f3-45c0-abcc-ab2b3b09a1c4

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : (1 : Real) ^ n = 1 := by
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
