-- Prove2me | solution 2 for WorkbookCorrected.plus_10133
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:52.211888+00:00
-- url     : https://prove2.me/submissions/1dcd3b7c-86e8-4d5b-9b38-f9a3a71635ff

import Mathlib.Tactic.NormNum
theorem solution : (2 * 10 * 100) = (10 * 2 * 100) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
