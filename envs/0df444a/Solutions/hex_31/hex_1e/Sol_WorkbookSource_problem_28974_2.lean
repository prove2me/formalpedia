-- Prove2me | solution 2 for WorkbookSource.problem_28974
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:05.64648+00:00
-- url     : https://prove2.me/submissions/3a9f3368-616d-46db-86f1-a841b6a56ce6

import Mathlib
open Real Nat
theorem solution : 23 * 4 - 1 - 5 = 86 := by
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
