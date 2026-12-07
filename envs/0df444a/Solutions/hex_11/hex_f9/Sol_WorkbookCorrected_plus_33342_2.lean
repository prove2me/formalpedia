-- Prove2me | solution 2 for WorkbookCorrected.plus_33342
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:27.253733+00:00
-- url     : https://prove2.me/submissions/75cf9c3b-75dd-47e3-8c51-0a28beb5e817

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 12 3) / 2 = 110 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
