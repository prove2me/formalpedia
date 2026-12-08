-- Prove2me | solution 2 for WorkbookCorrected.plus_21017
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T01:56:14.857771+00:00
-- url     : https://prove2.me/submissions/834b954a-1ac2-4c99-9e38-3a0cc01468d6

import Mathlib.Tactic.NormNum
theorem solution : 62400 + 118638 + 168948 + 213564 + 252720 + 286650 + 315588 + 339768 + 359424 + 374790 + 386100 + 393588 + 397488 + 398034 + 395460 + 390000 + 381888 + 371358 + 358644 + 343980 + 327600 + 309738 + 290628 + 270504 + 249600 + 228150 + 206388 + 184548 + 162864 + 141570 + 120900 + 101088 + 82368 + 64974 + 49140 + 35100 + 23088 + 13338 + 6084 + 1560 = 9178260 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
