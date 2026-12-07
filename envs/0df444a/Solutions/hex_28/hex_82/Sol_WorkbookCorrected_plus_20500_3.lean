-- Prove2me | solution 3 for WorkbookCorrected.plus_20500
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:38.457384+00:00
-- url     : https://prove2.me/submissions/5be7c7ab-4364-4e9c-ad05-429a99c4b61f

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
theorem solution : (29/45:ℚ) = (29/45:ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
