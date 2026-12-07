-- Prove2me | solution 2 for WorkbookCorrected.plus_26796
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:31.384616+00:00
-- url     : https://prove2.me/submissions/1ccae8b3-5de3-4764-9ec6-a8b935ab8317

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.choose 12 5)) - ((Nat.choose 10 3)) = 672 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
