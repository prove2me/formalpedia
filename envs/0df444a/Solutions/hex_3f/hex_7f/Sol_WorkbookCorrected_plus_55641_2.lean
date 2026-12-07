-- Prove2me | solution 2 for WorkbookCorrected.plus_55641
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:09:55.103292+00:00
-- url     : https://prove2.me/submissions/0260880b-ecb6-471f-8572-fff99d9d5d9a

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.factorial 7) * (Nat.factorial 4) * 70) = ((Nat.factorial 7) * (Nat.factorial 4) * (Nat.choose (4+5-1) (5-1))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
