-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.addCommRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:05.02867+00:00
-- url     : https://prove2.me/submissions/08d5d83d-523c-4570-9c4a-00da807e9f43

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) : a + b = b + a := by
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
