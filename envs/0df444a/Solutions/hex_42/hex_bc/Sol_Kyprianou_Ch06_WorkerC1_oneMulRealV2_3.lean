-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.oneMulRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.479021+00:00
-- url     : https://prove2.me/submissions/7b728ca7-2d53-4d6c-9e2a-c498c77a7b59

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : 1 * a = a := by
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
