-- Prove2me | solution 2 for WorkbookCorrected.plus_7897
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:19.506539+00:00
-- url     : https://prove2.me/submissions/294bcc56-4fdc-4d73-98a5-9cfcb58f69e9

import Mathlib.Tactic.NormNum
theorem solution : 1 + 2 + 3 + 4 = 10 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
