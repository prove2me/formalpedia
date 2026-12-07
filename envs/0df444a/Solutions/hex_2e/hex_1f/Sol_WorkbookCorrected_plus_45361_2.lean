-- Prove2me | solution 2 for WorkbookCorrected.plus_45361
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:00.315155+00:00
-- url     : https://prove2.me/submissions/e0be97f4-f6b8-464f-9253-b80c5b3d396c

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.factorial 15))/((Nat.factorial 9) * (Nat.factorial 6)) = 5005 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
