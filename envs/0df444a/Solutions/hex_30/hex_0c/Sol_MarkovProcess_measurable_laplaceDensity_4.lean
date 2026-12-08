-- Prove2me | solution 4 for MarkovProcess.measurable_laplaceDensity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:32:22.086628+00:00
-- url     : https://prove2.me/submissions/05b6111b-2739-4d03-b1b4-13122d3c4d51

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
import Mathlib

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
theorem solution (lam : ℝ) :
    Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-lam * t)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ENNReal.ofReal; try unfold Real.exp; try unfold lam; first | fun_prop | continuity | measurability | simp_all | aesop)
