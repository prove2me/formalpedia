-- Prove2me | solution 2 for WorkbookCorrected.plus_25577
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:48.260159+00:00
-- url     : https://prove2.me/submissions/05e8ada5-54bf-4ab2-9fa9-0bf5e9e41781

import Mathlib.Tactic.NormNum
theorem solution : 1 + 56 + 111 + 166 + 221 = 555 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
