-- Prove2me | solution 2 for WorkbookSource.problem_35936
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:17.0228+00:00
-- url     : https://prove2.me/submissions/49b27943-ff0f-4775-a517-567b9fc9495d

import Mathlib
open Real Nat
theorem solution (b h : ℝ) : (1 / 2 * (11 / 10 * b) * (9 / 10 * h) : ℝ) = 99 / 200 * (b * h) := by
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
