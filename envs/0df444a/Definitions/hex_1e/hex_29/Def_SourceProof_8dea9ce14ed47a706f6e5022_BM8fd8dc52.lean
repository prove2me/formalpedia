-- Prove2me | Definitions.hex_1e.hex_29.Def_SourceProof_8dea9ce14ed47a706f6e5022_BM8fd8dc52
-- name    : SourceProof_8dea9ce14ed47a706f6e5022_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:26.860595+00:00
-- url     : https://prove2.me/theorems/1e294201-1807-58c7-a931-d2b0c932163f
-- title:
--   Source proof: exists nat pow lt i Inf
-- statement:
--   This module preserves the source proof of exists nat pow lt i Inf in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L627-L653

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
import Definitions.hex_82.hex_c3.Def_SourceProof_307a8b6172712a8c1092febb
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

open Filter in
open scoped Topology in
theorem _root_.Prove2MeSourceProof.h_8dea9ce14ed47a706f6e5022 (hJ : Metric.ediam J < ∞) (hJ_finite : J.Finite)
    (hJ_nonempty : J.Nonempty) :
    ∃ k : ℕ, Metric.ediam J * 2⁻¹ ^ k < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t := by
  let ε₀ := Metric.ediam J
  suffices 0 < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t by
    suffices ∀ᶠ k in atTop,
        ε₀ * 2⁻¹ ^ k < ⨅ (s : J) (t : J) (_h : 0 < edist s t), edist s t from this.exists
    have h_tendsto : Tendsto (fun n ↦ ε₀ * 2⁻¹ ^ n) atTop (𝓝 0) := by
      rw [← mul_zero (ε₀ : ℝ≥0∞)]
      change Tendsto ((fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1 * p.2) ∘ (fun n : ℕ ↦ (ε₀, 2⁻¹ ^ n))) atTop
        (𝓝 (ε₀ * 0))
      refine (ENNReal.tendsto_mul (a := ε₀) (b := 0) (by simp) (.inr hJ.ne)).comp ?_
      refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
      exact ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr (by simp)
    exact h_tendsto.eventually_lt_const this
  -- `⊢ 0 < ⨅ s, ⨅ t, ⨅ (_ : 0 < edist s t), edist s t`, since `J` is nonempty and finite
  rw [iInf_subtype]
  change 0 < ⨅ s ∈ J, ⨅ (t : J) (_h : 0 < edist s t), edist s t
  rw [(_root_.Prove2MeSourceProof.h_307a8b6172712a8c1092febb (hs := hJ_finite)) hJ_nonempty]
  intro s hsJ
  rw [iInf_subtype]
  change 0 < ⨅ t ∈ J, ⨅ (_h : 0 < edist s t), edist s t
  rw [(_root_.Prove2MeSourceProof.h_307a8b6172712a8c1092febb (hs := hJ_finite)) hJ_nonempty]
  intro t htJ
  by_cases hst : 0 < edist s t <;> simp [hst]
end Together

end ProbabilityTheory


