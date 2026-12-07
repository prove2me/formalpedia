-- Prove2me | solution 2 for WorkbookCorrected.plus_12215
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:22.197771+00:00
-- url     : https://prove2.me/submissions/ad968dfa-8c69-4c26-9a5b-c01063ba527e

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
theorem solution : Real.sin (Real.pi / 2) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
