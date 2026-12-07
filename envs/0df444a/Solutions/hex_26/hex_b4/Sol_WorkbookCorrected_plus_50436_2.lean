-- Prove2me | solution 2 for WorkbookCorrected.plus_50436
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:39.584038+00:00
-- url     : https://prove2.me/submissions/96fd76b1-2128-44c1-b066-b4b9973a5ca9

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.choose 8 2) * 16) = 448 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
