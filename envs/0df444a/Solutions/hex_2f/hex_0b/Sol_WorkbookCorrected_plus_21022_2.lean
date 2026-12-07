-- Prove2me | solution 2 for WorkbookCorrected.plus_21022
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:58.238484+00:00
-- url     : https://prove2.me/submissions/69c79733-007c-4391-bec1-217c25611588

import Mathlib.Tactic.NormNum
theorem solution : 1 + 4 + 9 + 16 + 25 + 36 + 49 + 64 + 81 + 100 = 10 * 21 * 11 / 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
