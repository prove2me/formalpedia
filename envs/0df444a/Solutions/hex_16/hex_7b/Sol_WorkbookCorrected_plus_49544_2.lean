-- Prove2me | solution 2 for WorkbookCorrected.plus_49544
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:33.073801+00:00
-- url     : https://prove2.me/submissions/6cc98ed2-2789-4e94-8895-8b656e7884e4

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 3 1) * ((Nat.choose 5 2) + (Nat.choose 5 3)) * (Nat.choose 4 2) = 360 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
