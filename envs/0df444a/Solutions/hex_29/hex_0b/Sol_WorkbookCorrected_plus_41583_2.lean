-- Prove2me | solution 2 for WorkbookCorrected.plus_41583
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.655571+00:00
-- url     : https://prove2.me/submissions/58539508-7a35-4069-b4fa-9cfd8e51b13a

import Mathlib.Tactic.NormNum
theorem solution : 2 + 4 + 6 = 12 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
