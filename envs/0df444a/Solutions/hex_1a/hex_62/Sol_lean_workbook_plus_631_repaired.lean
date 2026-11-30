-- Prove2me | solution 1 for lean_workbook_plus_631_repaired
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-30T15:32:23.311329+00:00
-- url     : https://prove2.me/submissions/fe871267-639a-41c0-a6d7-a5378c90274f

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

theorem solution (b A : ℝ) :
    b^2 - b^2 * Real.sin A * Real.sin A = b^2 * (Real.cos A)^2 := by
  nlinarith [Real.sin_sq_add_cos_sq A]
