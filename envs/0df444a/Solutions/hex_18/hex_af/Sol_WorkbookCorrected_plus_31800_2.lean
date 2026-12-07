-- Prove2me | solution 2 for WorkbookCorrected.plus_31800
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:15.809622+00:00
-- url     : https://prove2.me/submissions/cc932756-5cb7-4afb-846a-4a3122ff113c

import Mathlib.Tactic.NormNum
theorem solution : 3125 + 2560 + 1080 + 320 + 80 = 7165 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
