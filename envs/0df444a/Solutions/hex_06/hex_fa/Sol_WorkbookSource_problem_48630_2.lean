-- Prove2me | solution 2 for WorkbookSource.problem_48630
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.012891+00:00
-- url     : https://prove2.me/submissions/8bb5d988-4c55-46b3-94bb-8b86bbafd38c

import Mathlib
open Real Nat
theorem solution : 5^99346 > 3^62336 := by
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
