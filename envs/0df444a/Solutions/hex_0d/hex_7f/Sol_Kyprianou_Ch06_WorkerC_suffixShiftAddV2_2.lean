-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.suffixShiftAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:29.738302+00:00
-- url     : https://prove2.me/submissions/31cd7451-b42f-4c80-9d04-d8c056b5d1d0

import Mathlib
set_option autoImplicit false
theorem solution
    (j i : Nat) : j + 1 + i = j + (1 + i) := by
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
