-- Prove2me | solution 2 for WorkbookCorrected.plus_73773
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:26.575658+00:00
-- url     : https://prove2.me/submissions/8ac31c80-0ea2-4c86-88f9-aeee5b533e75

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.factorial 6 / Nat.factorial 2 = 720 / 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
