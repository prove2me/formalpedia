-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.sqSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:42.363216+00:00
-- url     : https://prove2.me/submissions/7cb2c011-b097-4dab-8662-f00840fd24fc

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by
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
