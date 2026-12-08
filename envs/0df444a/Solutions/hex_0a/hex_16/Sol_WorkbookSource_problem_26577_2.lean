-- Prove2me | solution 2 for WorkbookSource.problem_26577
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:35.422282+00:00
-- url     : https://prove2.me/submissions/5750ba39-9322-4ca5-b47f-dca24693415d

import Mathlib
open Real Nat
theorem solution (x : ℝ) : x^2 + (x^2 - 1) + (2 - 2*x) + 2*x - 7 = 2*x^2 - 6 := by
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
