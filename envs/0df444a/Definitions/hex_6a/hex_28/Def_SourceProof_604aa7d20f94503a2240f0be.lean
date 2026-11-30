-- Prove2me | Definitions.hex_6a.hex_28.Def_SourceProof_604aa7d20f94503a2240f0be
-- name    : SourceProof_604aa7d20f94503a2240f0be
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:13:46.942645+00:00
-- url     : https://prove2.me/theorems/6a2897b3-0f55-4686-ad44-06c1c2c81861
-- title:
--   Source proof: lintegral sup rpow edist le of minimal cover
-- statement:
--   This module preserves the source proof of lintegral sup rpow edist le of minimal cover in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L311-L344

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
import Definitions.hex_28.hex_1c.Def_SourceProof_824307cde3ab35d02f67f515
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

theorem _root_.Prove2MeSourceProof.h_604aa7d20f94503a2240f0be (hp : 1 ≤ p)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hε : ∀ n, ε n ≤ Metric.ediam J)
    (hC : ∀ n, IsCover (ε n) J (C n)) (hC_subset : ∀ n, (C n : Set T) ⊆ J)
    (hC_card : ∀ n, #(C n) = coveringNumber (ε n) J)
    {c₁ : ℝ≥0∞} {d : ℝ} (h_cov : HasCoveringExponent J c₁ d)
    (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ M * c₁
        * (∑ j ∈ Finset.range (k - m),
          ε (m + j + 1) ^ (- d / p) * (ε (m + j) : ℝ≥0∞) ^ (q / p)) ^ p := by
  refine (_root_.Prove2MeSourceProof.h_824307cde3ab35d02f67f515 hp hX hC hC_subset hm).trans ?_
  rw [mul_assoc]
  gcongr _ * ?_
  have hC_card' n : (#(C n) : ℝ≥0∞) = coveringNumber (ε n) J := mod_cast hC_card n
  simp_rw [hC_card']
  calc (∑ x ∈ Finset.range (k - m), (coveringNumber (ε (m + x + 1)) J) ^ (1 / p)
      * (ε (m + x) : ℝ≥0∞) ^ (q / p)) ^ p
  _ ≤ (∑ x ∈ Finset.range (k - m), (c₁ * (ε (m + x + 1) : ℝ≥0∞)⁻¹ ^ d) ^ (1 / p)
      * (ε (m + x) : ℝ≥0∞) ^ (q / p)) ^ p := by
    gcongr with x hx
    exact h_cov.coveringNumber_le (ε (m + x + 1)) (hε _)
  _ = c₁ * (∑ x ∈ Finset.range (k - m), ((ε (m + x + 1) : ℝ≥0∞)⁻¹ ^ (d / p))
      * (ε (m + x) : ℝ≥0∞) ^ (q / p)) ^ p := by
    have : c₁= (c₁ ^ (1 / p)) ^ p := by rw [← ENNReal.rpow_mul]; field_simp; simp
    conv_rhs => rw [this]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), Finset.mul_sum]
    congr with i
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_assoc]
    field_simp
  _ = c₁ * (∑ j ∈ Finset.range (k - m), (ε (m + j + 1) : ℝ≥0∞) ^ (-d / p)
      * ε (m + j) ^ (q / p)) ^ p := by
    congr with i
    rw [ENNReal.inv_rpow, neg_div, ENNReal.rpow_neg]
end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

end Together

end ProbabilityTheory


