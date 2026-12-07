-- Prove2me | solution 3 for MarkovProcess.ContinuousPath.survivalSet_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:12.894509+00:00
-- url     : https://prove2.me/submissions/73a076ce-be7e-459b-b0b2-358b5c251910

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
theorem solution :
    {t : ℝ | ((Real.toNNReal t : NNReal) : ℝ≥0∞) < ⊤} ∩ Set.Ioi 0 = Set.Ioi 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
