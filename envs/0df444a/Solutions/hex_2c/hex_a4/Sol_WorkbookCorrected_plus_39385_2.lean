-- Prove2me | solution 2 for WorkbookCorrected.plus_39385
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:03:56.552755+00:00
-- url     : https://prove2.me/submissions/81de98b9-1814-44f9-9ab8-78a499270739

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 8) / ((Nat.factorial 2) * (Nat.factorial 2) * (Nat.factorial 2) * (Nat.factorial 2)) = 2520 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
