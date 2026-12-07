-- Prove2me | solution 2 for WorkbookCorrected.plus_20865
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:09.688961+00:00
-- url     : https://prove2.me/submissions/15ac2fbd-0868-4819-9043-34b53f68181f

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 7 3) = 35 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
