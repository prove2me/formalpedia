-- Prove2me | Definitions.hex_e3.hex_95.Def_SourceProof_9e80280aeb7f57f7382662ac
-- name    : SourceProof_9e80280aeb7f57f7382662ac
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:07:26.671789+00:00
-- url     : https://prove2.me/theorems/e3956be0-1ecb-4019-9e5f-9df7644f075d
-- title:
--   Source proof: covering Number closed EBall le three mul
-- statement:
--   This module preserves the source proof of covering Number closed EBall le three mul in the Covering Number development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L295-L316

import Definitions.hex_b5.hex_bd.Def_SourceProof_611abe6e3f40f9fc7be9000d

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


theorem _root_.Prove2MeSourceProof.h_9e80280aeb7f57f7382662ac [Nontrivial E]
    {x : E} {r : ℝ≥0} (hr_zero : r ≠ 0) (hε : ε ≤ r) :
    (coveringNumber ε (closedEBall x r) : ℝ≥0∞)
      ≤ (3 * r / (ε : ℝ≥0∞)) ^ Module.finrank ℝ E := by
  by_cases hε_zero : ε = 0
  · simp only [hε_zero, coveringNumber_zero, Metric.closedEBall_coe, ENNReal.coe_zero]
    rw [ENNReal.div_zero, ENNReal.top_pow]
    · exact le_top
    · exact Module.finrank_pos.ne'
    · simp [hr_zero]
  refine (_root_.Prove2MeSourceProof.h_611abe6e3f40f9fc7be9000d _ _ _).trans ?_
  let d := Module.finrank ℝ E
  calc (2 * r / (ε : ℝ≥0∞) + 1) ^ d
  _ ≤ (2 * r / (ε : ℝ≥0∞) + r / (ε : ℝ≥0∞)) ^ d := by
    gcongr
    rw [ENNReal.le_div_iff_mul_le (.inl <| mod_cast hε_zero) (.inr (by simp)), one_mul]
    exact mod_cast hε
  _ = (3 * r / (ε : ℝ≥0∞)) ^ d := by
    congr
    rw [← two_add_one_eq_three, add_mul, one_mul, ENNReal.add_div]
end Metric

end Volume


