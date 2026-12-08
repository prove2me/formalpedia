-- Prove2me | solution 2 for WorkbookSource.problem_53845
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.227099+00:00
-- url     : https://prove2.me/submissions/756a6253-a5b2-4add-8df4-04670e6ed7bc

import Mathlib
open Real Nat
theorem solution : (15:ℝ)^16 > 16^15 := by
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
