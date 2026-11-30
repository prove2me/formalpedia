-- Prove2me | Definitions.hex_f0.hex_c1.Def_SourceProof_79f61778b51d352268f849f8
-- name    : SourceProof_79f61778b51d352268f849f8
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:21:31.633234+00:00
-- url     : https://prove2.me/theorems/f0c1e921-71a0-530a-a9d8-a3b4466701d2
-- title:
--   Source proof: second term bound
-- statement:
--   This module preserves the source proof of second term bound in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L538-L553

import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Definitions.hex_b6.hex_0e.Def_SourceProof_6dec83132bd9fad97f9eee54_BM8fd8dc52
import Definitions.hex_ca.hex_9a.Def_SourceProof_960fca2e756bbfdee2c55f24_BM8fd8dc52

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

theorem _root_.Prove2MeSourceProof.h_79f61778b51d352268f849f8 {C : ℕ → Finset T} {k m : ℕ}
    (hX : IsAEKolmogorovProcess X P p q M) {ε₀ : ℝ≥0} (hε : ε₀ ≤ Metric.ediam J)
    (hC : ∀ n, IsCover (ε₀ * 2⁻¹ ^ n) J (C n)) (hC_subset : ∀ n, (C n : Set T) ⊆ J)
    (hC_card : ∀ n, #(C n) = coveringNumber (ε₀ * 2⁻¹ ^ n) J)
    {c₁ : ℝ≥0∞} {d : ℝ} (hdq : d < q)
    (h_cov : HasCoveringExponent J c₁ d)
    (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ 2 ^ d * M * c₁ * (2 * ε₀ * 2⁻¹ ^ m) ^ (q - d) * Cp d p q := by
  have h_diam_lt_top : Metric.ediam J < ∞ := h_cov.ediam_lt_top
  rw [ProbabilityTheory.Cp, mul_max, mul_one_div, mul_one_div]
  rcases le_total p 1 with hX.p_pos | hX.p_pos
  · exact (_root_.Prove2MeSourceProof.h_960fca2e756bbfdee2c55f24 hX.p_pos hX hε
      hC hC_subset hC_card hdq h_cov hm).trans (le_max_right _ _)
  · exact (_root_.Prove2MeSourceProof.h_6dec83132bd9fad97f9eee54 hX.p_pos hX hε
      hC hC_subset hC_card hdq h_cov hm).trans (le_max_left _ _)
end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

end Together

end ProbabilityTheory


