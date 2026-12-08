-- Prove2me | solution 2 for WorkbookSource.problem_51028
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:13.420331+00:00
-- url     : https://prove2.me/submissions/cf9dc61a-575c-4fa5-8dda-1e9490bce2f1

import Mathlib
open Real Nat
theorem solution (r : ℝ) : 2 * r * (r ^ 2 * π) = 2 * r ^ 3 * π := by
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
