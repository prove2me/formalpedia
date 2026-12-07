-- Prove2me | solution 2 for WorkbookCorrected.plus_55698
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:39.665594+00:00
-- url     : https://prove2.me/submissions/87a01caa-e003-45bc-afd1-5d4e89a6d498

import Mathlib
theorem solution : Nat.choose (24 - 4) 5 = 15504 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
