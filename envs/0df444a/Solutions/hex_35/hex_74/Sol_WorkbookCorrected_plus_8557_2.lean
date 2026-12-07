-- Prove2me | solution 2 for WorkbookCorrected.plus_8557
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:25.1953+00:00
-- url     : https://prove2.me/submissions/bd4ec59e-bf27-4020-8c79-eb3d66640cd1

import Mathlib.Tactic.NormNum
theorem solution : 233 - 23 - 14 + 4 = 200 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
