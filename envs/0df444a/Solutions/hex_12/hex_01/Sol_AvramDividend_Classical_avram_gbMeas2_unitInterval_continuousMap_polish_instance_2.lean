-- Prove2me | solution 2 for AvramDividend.Classical.avram_gbMeas2_unitInterval_continuousMap_polish_instance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:28:31.567225+00:00
-- url     : https://prove2.me/submissions/6e2400a0-9976-4980-80f2-4b81d98b7b66

import Mathlib
open MeasureTheory
noncomputable section
theorem solution :
    PolishSpace C(unitInterval, ℝ) := by 
  first | rfl | trivial | tauto
