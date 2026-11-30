-- Prove2me | solution 1 for Metric.HasCoveringExponent.ediam_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:21:03.371028+00:00
-- url     : https://prove2.me/submissions/0d636b38-87ea-4c94-8c01-daedbd09e5ad

import Definitions.hex_f2.hex_78.Def_SourceProof_64bf35cd5db71b39a8c05b8c
import Definitions.hex_7c.hex_47.Def_BrownianMotion_Continuity_CoveringNumber_F000_BM8fd8dc52
import Definitions.hex_d0.hex_27.Def_BrownianMotion_P2MCompat_Mathlib_Topology_MetricSpace_CoveringExponent_F000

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


theorem solution
    (h : HasCoveringExponent A c d) (hd : 0 < d) :
    Metric.ediam A ≤ c ^ d⁻¹ := by
  first
  | exact Prove2MeSourceProof.h_64bf35cd5db71b39a8c05b8c
  | apply Prove2MeSourceProof.h_64bf35cd5db71b39a8c05b8c <;> assumption
