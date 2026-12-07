-- Prove2me | solution 2 for WorkbookCorrected.plus_73555
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:29.37804+00:00
-- url     : https://prove2.me/submissions/fe607c17-62d4-48b0-b514-ae4010142e4d

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (20 : ℕ) + 360 + 1080 + 400 = 1860 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
