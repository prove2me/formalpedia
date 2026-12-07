-- Prove2me | Definitions.hex_e0.hex_ad.Def_SourceProof_3d7f02d9f966195cf93d50b0
-- name    : SourceProof_3d7f02d9f966195cf93d50b0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:47:51.523031+00:00
-- url     : https://prove2.me/theorems/e0ad41f8-0a54-44de-8223-dc3ac01edc62
-- title:
--   Source proof: le measure of is Separated
-- statement:
--   This module preserves the source proof of le measure of is Separated in the Covering Number development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L178-L197

import Batteries.Tactic.OpenPrivate
import Definitions.hex_7c.hex_47.Def_BrownianMotion_Continuity_CoveringNumber_F000_BM8fd8dc52

open private le_measure_of_isSeparated_of_countable from Definitions.hex_7c.hex_47.Def_BrownianMotion_Continuity_CoveringNumber_F000_BM8fd8dc52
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


theorem _root_.Prove2MeSourceProof.h_3d7f02d9f966195cf93d50b0 (hC : IsSeparated ε C) (h_subset : C ⊆ A) :
    C.encard * μ (closedEBall (0 : E) (ε / 2))
      ≤ μ (A + closedEBall (0 : E) (ε / 2)) := by
  by_cases hC_fin : C.Finite
  · exact le_measure_of_isSeparated_of_countable μ hC_fin.countable hC h_subset
  -- an infinite set contains a countable infinite subset
  let C' := Set.range (Subtype.val ∘ (Set.Infinite.natEmbedding C hC_fin))
  have hC'C : C' ⊆ C := by
    rintro _ ⟨n, rfl⟩
    exact (Set.Infinite.natEmbedding C hC_fin n).2
  have hC'_inf : C'.Infinite := Set.infinite_range_of_injective
    (Subtype.val_injective.comp (Set.Infinite.natEmbedding C hC_fin).injective)
  calc C.encard * μ (closedEBall (0 : E) (ε / 2))
  _ = C'.encard * μ (closedEBall (0 : E) (ε / 2)) := by
    rw [Set.Infinite.encard_eq hC_fin, hC'_inf.encard_eq]
  _ ≤ μ (A + closedEBall (0 : E) (ε / 2)) :=
    le_measure_of_isSeparated_of_countable μ (Set.countable_range _) (hC.subset hC'C)
      (hC'C.trans h_subset)
end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ε : ℝ≥0}

end Metric

end Volume


