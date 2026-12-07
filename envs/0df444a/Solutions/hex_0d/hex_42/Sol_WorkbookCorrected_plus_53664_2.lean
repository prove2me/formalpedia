-- Prove2me | solution 2 for WorkbookCorrected.plus_53664
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:13:09.004564+00:00
-- url     : https://prove2.me/submissions/bb21ef8f-7250-475c-bad9-8d768d4a63b6

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.factorial 10 / (60 * 60 * 24) = 42 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
