-- Prove2me | solution 3 for MarkovProcess.measurable_laplaceDensity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:36.858102+00:00
-- url     : https://prove2.me/submissions/247b1588-2a40-4e7b-ac39-e2b2dec80aac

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
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
