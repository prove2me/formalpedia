-- Prove2me | Definitions.hex_f5.hex_74.Def_SourceProof_860cb7a88ca360af53c6a997
-- name    : SourceProof_860cb7a88ca360af53c6a997
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:41.910985+00:00
-- url     : https://prove2.me/theorems/f5740113-6378-44e4-850c-d081ca9848a6
-- title:
--   Source proof: scale change lintegral i Sup
-- statement:
--   This module preserves the source proof of scale change lintegral i Sup in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L655-L669

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
import Definitions.hex_a6.hex_2e.Def_SourceProof_1c6f97045bd10ef6d64f685f
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.EMetricSpace.PairReduction

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Stochastic processes satisfying the Kolmogorov condition

-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal NNReal Finset

section Aux

end Aux

namespace ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability

section FirstTerm

variable {J : Set T}

end FirstTerm

section SecondTerm

variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

theorem _root_.Prove2MeSourceProof.h_860cb7a88ca360af53c6a997
    {C : ℕ → Finset T}
    (hX : IsAEKolmogorovProcess X P p q M) (δ : ℝ≥0∞) (m k : ℕ) :
    ∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ}), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 2 ^ p * ∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }),
          edist (X (chainingSeq C s k m) ω) (X (chainingSeq C t k m) ω) ^ p ∂P
        + 4 ^ p * ∫⁻ ω, ⨆ (s : C k), edist (X s ω) (X (chainingSeq C s k m) ω) ^ p ∂P := by
  rw [← lintegral_const_mul'', ← lintegral_const_mul'', ← lintegral_add_left']
  rotate_left
  · refine (AEMeasurable.iSup fun s ↦ AEMeasurable.iSup fun t ↦ ?_).const_mul _
    exact hX.aemeasurable_edist.pow_const _
  · exact AEMeasurable.iSup fun t ↦ hX.aemeasurable_edist.pow_const _
  · exact AEMeasurable.iSup fun s ↦ AEMeasurable.iSup fun t ↦ hX.aemeasurable_edist.pow_const _
  gcongr with ω
  exact _root_.Prove2MeSourceProof.h_1c6f97045bd10ef6d64f685f m (fun s ↦ X s ω) _ _ hX.p_pos.le
end Together

end ProbabilityTheory


