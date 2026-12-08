-- Prove2me | solution 2 for WorkbookSource.problem_41109
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:13.400027+00:00
-- url     : https://prove2.me/submissions/37a9a4bf-e152-4ec3-9e68-5dafb72ee445

import Mathlib
open Real Nat
theorem solution (p : ℝ) :
  p * 0.9 * 1.2 = p * 1.2 * 0.9 := by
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
