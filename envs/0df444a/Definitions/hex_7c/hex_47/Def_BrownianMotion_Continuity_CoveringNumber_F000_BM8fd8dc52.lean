-- Prove2me | Definitions.hex_7c.hex_47.Def_BrownianMotion_Continuity_CoveringNumber_F000_BM8fd8dc52
-- name    : BrownianMotion_Continuity_CoveringNumber_F000_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:32:35.35563+00:00
-- url     : https://prove2.me/theorems/7c47bfc1-2908-48dd-b913-6cf4f4cf75fb
-- title:
--   BrownianMotion definitions: Covering Number
-- statement:
--   This module preserves the definitions and supporting declarations in the Covering Number development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L162-L176

import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Definitions.hex_16.hex_be.Def_SourceProof_1676c84b9c09749ede155cfa
import Definitions.hex_bc.hex_76.Def_SourceProof_e91d95a57427076e8642ce15
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covering and packing numbers

### References
- Vershynin, High-Dimensional Probability (section 4.2)
-/

@[expose] public section

open EMetric Set Metric
open scoped ENNReal NNReal

section PseudoEMetricSpace

variable {E : Type*} [PseudoEMetricSpace E] {r ε ε' : ℝ≥0} {A B C : Set E}

end PseudoEMetricSpace

section Volume

open MeasureTheory Measure

namespace Metric

section Measure

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} {A C : Set E}

private lemma le_measure_of_isSeparated_of_countable (hC_count : C.Countable) (hC : IsSeparated ε C)
    (h_subset : C ⊆ A) :
    C.encard * μ (closedEBall (0 : E) (ε / 2)) ≤ μ (A + closedEBall (0 : E) (ε / 2)) := by
  calc C.encard * μ (closedEBall (0 : E) (ε / 2))
  _ = ∑' x : C, μ (closedEBall (x : E) (ε / 2)) := by
    simp_rw [_root_.Prove2MeSourceProof.h_e91d95a57427076e8642ce15 μ _ (ε / 2 : ℝ≥0∞), ENNReal.tsum_const]
    simp
  _ = μ (⋃ x ∈ C, closedEBall x (ε / 2)) :=
    (measure_biUnion hC_count (_root_.Prove2MeSourceProof.h_1676c84b9c09749ede155cfa (hs := hC))
      fun _ _ ↦ Metric.isClosed_closedEBall.measurableSet).symm
  _ ≤ μ (A + closedEBall (0 : E) (ε / 2)) := by
    refine measure_mono fun x hx ↦ ?_
    obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨y, h_subset hy, x - y, ?_, by simp⟩
    rwa [Metric.mem_closedEBall, edist_zero_right, ← edist_eq_enorm_sub]
end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ε : ℝ≥0}

end Metric

end Volume


