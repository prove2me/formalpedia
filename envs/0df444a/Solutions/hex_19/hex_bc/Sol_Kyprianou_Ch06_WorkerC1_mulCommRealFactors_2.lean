-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.mulCommRealFactors
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:04.699107+00:00
-- url     : https://prove2.me/submissions/f7e9b6a4-c3bb-4785-b88b-f5cab1aab876

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a * b = b * a := by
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
