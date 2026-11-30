-- Prove2me | Definitions.hex_ca.hex_73.Def_SourceProof_1a7606422b7c650c774e5e07
-- name    : SourceProof_1a7606422b7c650c774e5e07
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:37.294721+00:00
-- url     : https://prove2.me/theorems/ca735e79-a748-4e52-bcb9-1bef674f2383
-- title:
--   Source proof: packing Number mul le measure
-- statement:
--   This module preserves the source proof of packing Number mul le measure in the Covering Number development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L199-L205

import Definitions.hex_e0.hex_ad.Def_SourceProof_3d7f02d9f966195cf93d50b0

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


theorem _root_.Prove2MeSourceProof.h_1a7606422b7c650c774e5e07 (A : Set E) (ε : ℝ≥0) :
    packingNumber ε A * μ (closedEBall (0 : E) (ε / 2))
      ≤ μ (A + closedEBall (0 : E) (ε / 2)) := by
  simp_rw [packingNumber, ENat.toENNReal_iSup, ENNReal.iSup_mul]
  exact iSup_le fun C ↦ iSup₂_le fun hC₁ hC₂ ↦ _root_.Prove2MeSourceProof.h_3d7f02d9f966195cf93d50b0 μ hC₂ hC₁
end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ε : ℝ≥0}

end Metric

end Volume


