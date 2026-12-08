-- Prove2me | solution 2 for WorkbookSource.problem_49585
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:14.400208+00:00
-- url     : https://prove2.me/submissions/f5c01e46-1432-4d78-b25a-9ef297aa981f

import Mathlib
open Real Nat
theorem solution (x : ℝ) (h : 3 * x < π) : x < π / 3 := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
