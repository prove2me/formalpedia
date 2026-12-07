-- Prove2me | solution 2 for WorkbookCorrected.plus_24398
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:19.602529+00:00
-- url     : https://prove2.me/submissions/d815a307-e64b-4627-92e9-f9261d1c7710

import Mathlib.Tactic.NormNum
theorem solution : 2 + 3 + 4 + 5 = 14 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
