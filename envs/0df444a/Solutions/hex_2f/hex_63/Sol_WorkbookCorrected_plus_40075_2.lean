-- Prove2me | solution 2 for WorkbookCorrected.plus_40075
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:43.210177+00:00
-- url     : https://prove2.me/submissions/523ca768-39a5-48af-a5d0-3db6cae3718b

import Mathlib.Tactic.NormNum
theorem solution : 2000 + 2001 + 2002 + 2003 + 2004 + 2005 + 2006 = 14021 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
