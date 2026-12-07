-- Prove2me | solution 3 for WorkbookCorrected.plus_35143
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:57.028479+00:00
-- url     : https://prove2.me/submissions/408ac95a-938c-4cb7-9a8e-f183e890bf0d

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 12)/(((Nat.factorial 3)*(Nat.factorial 9))) = 220 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
