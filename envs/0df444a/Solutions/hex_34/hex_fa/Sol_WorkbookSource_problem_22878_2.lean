-- Prove2me | solution 2 for WorkbookSource.problem_22878
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:13.443108+00:00
-- url     : https://prove2.me/submissions/f017c85a-8bf7-4dca-9cf7-6665c60b6bdb

import Mathlib
open Real Nat
theorem solution : (choose 24 5) - (choose 20 5) = 27000 := by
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
