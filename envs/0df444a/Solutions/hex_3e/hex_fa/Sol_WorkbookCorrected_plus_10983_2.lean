-- Prove2me | solution 2 for WorkbookCorrected.plus_10983
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:19.086928+00:00
-- url     : https://prove2.me/submissions/8a0db846-c2b0-4f43-897e-f00bc01f39a6

import Mathlib.Tactic.NormNum
theorem solution : 5*(9+6+5+3) = 115 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
