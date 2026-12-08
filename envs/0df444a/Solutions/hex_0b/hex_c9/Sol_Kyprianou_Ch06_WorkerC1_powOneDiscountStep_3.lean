-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.powOneDiscountStep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.170476+00:00
-- url     : https://prove2.me/submissions/bb0bfd52-180f-425d-b5ba-b7c61a6c7d87

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a ^ 1 = a := by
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
