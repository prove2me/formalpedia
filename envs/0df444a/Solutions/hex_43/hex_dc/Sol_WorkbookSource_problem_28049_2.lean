-- Prove2me | solution 2 for WorkbookSource.problem_28049
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:04.058081+00:00
-- url     : https://prove2.me/submissions/76e35512-c003-46b2-a8b5-c0be4b7ceead

import Mathlib
open Real Nat
theorem solution : 5108^35 > 5380^32 := by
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
