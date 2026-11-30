-- Prove2me | Definitions.hex_b5.hex_bd.Def_SourceProof_611abe6e3f40f9fc7be9000d
-- name    : SourceProof_611abe6e3f40f9fc7be9000d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:22.838097+00:00
-- url     : https://prove2.me/theorems/b5bdf0d9-35ac-5889-96ac-11c6f2ce69fb
-- title:
--   Source proof: covering Number closed EBall le
-- statement:
--   This module preserves the source proof of covering Number closed EBall le in the Covering Number development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L267-L289

import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Definitions.hex_75.hex_07.Def_SourceProof_42193fa7982cadebd8e63a52
import Definitions.hex_a1.hex_f5.Def_SourceProof_b9096dfdb49883b9fc0851b7
import Definitions.hex_01.hex_40.Def_SourceProof_f563fdf33ea75d4b392b5c47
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

end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ε : ℝ≥0}


theorem _root_.Prove2MeSourceProof.h_611abe6e3f40f9fc7be9000d (ε : ℝ≥0) (x : E) (r : ℝ≥0) :
    (coveringNumber ε (closedEBall x r) : ℝ≥0∞)
      ≤ (2 * r / (ε : ℝ≥0∞) + 1) ^ Module.finrank ℝ E := by
  borelize E
  obtain _ | _ := subsingleton_or_nontrivial E
  · simp only [Module.finrank_zero_of_subsingleton, pow_zero]
    norm_cast
    grw [coveringNumber_le_encard_self, Set.encard_le_one_iff]
    exact fun a b _ _ ↦ Subsingleton.allEq a b
  obtain rfl | hr := eq_zero_or_pos r
  · simp
  obtain rfl | hε' := eq_zero_or_pos ε
  · simp only [ENNReal.coe_zero]
    rw [ENNReal.div_zero (by simp [hr.ne'])]
    simp [ENNReal.top_pow Module.finrank_pos.ne']
  grw [_root_.Prove2MeSourceProof.h_b9096dfdb49883b9fc0851b7 addHaar (closedEBall x r) hε'.ne',
    _root_.Prove2MeSourceProof.h_f563fdf33ea75d4b392b5c47, _root_.Prove2MeSourceProof.h_42193fa7982cadebd8e63a52,
    ← ENNReal.div_mul, ENNReal.add_div, ← mul_one_div (ε / 2 : ℝ≥0∞), ← ENNReal.mul_div_mul_comm,
    mul_comm (ε : ℝ≥0∞) 1, ENNReal.mul_div_mul_right, add_mul, ENNReal.div_mul_cancel,
    ENNReal.mul_comm_div, mul_comm (2 : ℝ≥0∞), mul_div_assoc]
  all_goals simp_all [hε'.ne']
end Metric

end Volume


