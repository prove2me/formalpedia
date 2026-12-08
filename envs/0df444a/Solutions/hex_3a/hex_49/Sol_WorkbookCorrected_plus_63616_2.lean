-- Prove2me | solution 2 for WorkbookCorrected.plus_63616
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T01:32:05.584514+00:00
-- url     : https://prove2.me/submissions/a131d831-1b74-47cb-a05e-61ee046557f1

import Mathlib.Tactic.NormNum
theorem solution : 98 + 96 + 94 + 92 + 90 + 88 + 86 + 84 + 82 + 80 + 78 + 76 + 74 + 72 + 70 + 68 + 66 + 64 + 62 + 60 + 58 + 56 + 54 + 52 + 50 + 48 + 46 + 44 + 42 + 40 + 38 + 36 + 34 + 32 + 30 + 28 + 26 + 24 + 22 + 20 + 18 + 16 + 14 + 12 + 10 + 8 + 6 + 4 + 2 + 0 = 2450 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
