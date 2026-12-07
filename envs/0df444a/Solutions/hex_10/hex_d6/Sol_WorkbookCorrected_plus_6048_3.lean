-- Prove2me | solution 3 for WorkbookCorrected.plus_6048
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:17.365551+00:00
-- url     : https://prove2.me/submissions/24ca8d80-1ac8-469b-9d74-e36b300c468d

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 64 2) = 2016 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
