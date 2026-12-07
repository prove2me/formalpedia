-- Prove2me | solution 2 for WorkbookCorrected.plus_40877
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:12.866085+00:00
-- url     : https://prove2.me/submissions/2c485c3b-581c-437d-ab3a-c4d21fdbe297

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
theorem solution : (0:ℚ) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = (0:ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
