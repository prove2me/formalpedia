-- Prove2me | solution 2 for WorkbookCorrected.plus_68927
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:45.68923+00:00
-- url     : https://prove2.me/submissions/a05ddc60-cb13-4bbf-b00a-7c1238bdbf91

import Mathlib.Data.Nat.Choose.Basic
theorem solution : Nat.choose (52 - 5) 2 = 1081 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
