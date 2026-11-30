-- Prove2me | solution 1 for isCoverWithBoundedCoveringNumber_Ico_nnreal_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:21:36.015733+00:00
-- url     : https://prove2.me/submissions/861795b4-9eb5-4a78-8938-3a47f375963e

import Definitions.hex_45.hex_bb.Def_SourceProof_d1a487caa014d0e54d27e90d_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covers by sets with bounded covering exponent

-/


open MeasureTheory Metric
open scoped ENNReal NNReal

variable {T : Type*} [PseudoEMetricSpace T] {A : Set T} {c : ℝ≥0∞} {ε : ℝ≥0} {d : ℝ}

open scoped Pointwise in
theorem solution :
    IsCoverWithBoundedCoveringNumber (fun n ↦ Set.Ico (0 : ℝ≥0) (n + 1)) Set.univ
      (fun n ↦ 3 * (n + 1)) (fun _ ↦ 1) := by
  first
  | exact Prove2MeSourceProof.h_d1a487caa014d0e54d27e90d
  | apply Prove2MeSourceProof.h_d1a487caa014d0e54d27e90d <;> assumption
