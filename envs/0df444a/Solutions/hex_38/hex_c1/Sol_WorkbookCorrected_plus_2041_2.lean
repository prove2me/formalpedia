-- Prove2me | solution 2 for WorkbookCorrected.plus_2041
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T01:52:06.947402+00:00
-- url     : https://prove2.me/submissions/4b5e7b39-c817-43d1-950f-14c685349743

import Mathlib.Tactic.NormNum
theorem solution : 1 + 30 + 435 + 4060 + 27405 + 142506 + 593775 + 2035800 + 5852925 + 14307150 + 30045015 + 54627300 + 86493225 + 119759850 + 145422675 + 155117520 + 145422675 + 119759850 + 86493225 + 54627300 + 30045015 + 14307150 + 5852925 + 2035800 + 593775 + 142506 + 27405 + 4060 + 435 + 30 + 1 = 1073741824 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
