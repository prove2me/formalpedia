-- Prove2me | Definitions.hex_a1.hex_f5.Def_SourceProof_b9096dfdb49883b9fc0851b7
-- name    : SourceProof_b9096dfdb49883b9fc0851b7
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:59:25.374354+00:00
-- url     : https://prove2.me/theorems/a1f590e6-016b-5315-bf8a-5e27747f1c48
-- title:
--   Source proof: covering Number le measure div
-- statement:
--   This module preserves the source proof of covering Number le measure div in the Covering Number development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L227-L239

import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Definitions.hex_ca.hex_73.Def_SourceProof_1a7606422b7c650c774e5e07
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


theorem _root_.Prove2MeSourceProof.h_b9096dfdb49883b9fc0851b7 [ProperSpace E] (A : Set E) (hε : ε ≠ 0) :
    coveringNumber ε A
      ≤ μ (A + closedEBall (0 : E) (ε / 2)) / μ (closedEBall (0 : E) (ε / 2)) := by
  have h_pos : μ (closedEBall (0 : E) (ε / 2)) ≠ 0 :=
    (measure_closedEBall_pos μ _ (ENNReal.div_ne_zero.2 ⟨mod_cast hε, by norm_num⟩)).ne'
  have h_top : μ (closedEBall (0 : E) (ε / 2)) ≠ ⊤ := by
    rw [show (ε : ℝ≥0∞) / 2 = ↑(ε / 2) by simp, Metric.closedEBall_coe]
    exact (isCompact_closedBall _ _).measure_ne_top
  rw [ENNReal.le_div_iff_mul_le (.inl h_pos) (.inl h_top)]
  grw [coveringNumber_le_packingNumber]
  exact _root_.Prove2MeSourceProof.h_1a7606422b7c650c774e5e07 μ A ε
end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ε : ℝ≥0}

end Metric

end Volume


