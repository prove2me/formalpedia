-- Prove2me | Definitions.hex_ca.hex_9a.Def_SourceProof_960fca2e756bbfdee2c55f24_BM8fd8dc52
-- name    : SourceProof_960fca2e756bbfdee2c55f24_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:17:43.452219+00:00
-- url     : https://prove2.me/theorems/ca9aaeca-eca8-4356-9812-e08a1ea10dde
-- title:
--   Source proof: lintegral sup rpow edist le of minimal cover two of le one
-- statement:
--   This module preserves the source proof of lintegral sup rpow edist le of minimal cover two of le one in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L467-L532

import Definitions.hex_8e.hex_b8.Def_SourceProof_a9fb70a0dfbf30757b23f596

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

theorem _root_.Prove2MeSourceProof.h_960fca2e756bbfdee2c55f24 (hp : p ≤ 1)
    (hX : IsAEKolmogorovProcess X P p q M) {ε₀ : ℝ≥0} (hε : ε₀ ≤ Metric.ediam J)
    (hC : ∀ n, IsCover (ε₀ * 2⁻¹ ^ n) J (C n)) (hC_subset : ∀ n, (C n : Set T) ⊆ J)
    (hC_card : ∀ n, #(C n) = coveringNumber (ε₀ * 2⁻¹ ^ n) J)
    {c₁ : ℝ≥0∞} {d : ℝ} (hdq : d < q)
    (h_cov : HasCoveringExponent J c₁ d)
    (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ 2 ^ d * M * c₁ * (2 * (ε₀ : ℝ≥0∞) * 2⁻¹ ^ m) ^ (q - d) / (2 ^ (q - d) - 1) := by
  have h_diam_lt_top : Metric.ediam J < ∞ := h_cov.ediam_lt_top
  have hε' : ε₀ ≠ ∞ := (hε.trans_lt h_diam_lt_top).ne
  refine (_root_.Prove2MeSourceProof.h_a9fb70a0dfbf30757b23f596 hp hX ?_ hC hC_subset
    hC_card h_cov hm).trans ?_
  · intro n
    rw [← mul_one (Metric.ediam J), ENNReal.coe_mul]
    gcongr
    norm_cast
    apply pow_le_one₀ <;> norm_num
  rw [mul_comm _ c₁]
  conv_rhs => rw [mul_comm _ c₁]
  simp only [mul_assoc, mul_div_assoc]
  gcongr c₁ * ?_
  simp only [← mul_assoc]
  rw [mul_comm (2 ^ d), mul_assoc]
  gcongr M * ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_pow]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_ofNat]
  calc ∑ j ∈ Finset.range (k - m),
      ((ε₀ : ℝ≥0∞) * 2⁻¹ ^ (m + j + 1)) ^ (-d) * ((ε₀ : ℝ≥0∞) * 2⁻¹ ^ (m + j)) ^ q
    _ = ∑ j ∈ Finset.range (k - m), ((ε₀ : ℝ≥0∞) * 2⁻¹ ^ (m + j)) ^ (q - d) * 2⁻¹ ^ (-d) := by
      congr with j
      rw [pow_add, ← mul_assoc, ENNReal.mul_rpow_of_ne_top
        (by apply ENNReal.mul_ne_top <;> simp [hε']) (by simp)]
      rw [mul_comm, ← mul_assoc,
        ← ENNReal.rpow_add_of_add_pos (by apply ENNReal.mul_ne_top <;> simp [hε']),
        pow_one, ← sub_eq_add_neg]
      bound
    _ ≤ 2 ^ d * ((2 * ε₀ * 2⁻¹ ^ m) ^ (q - d) / (2 ^ (q - d) - 1)) := ?_
  rw [← Finset.sum_mul, ENNReal.mul_rpow_of_nonneg _ _ (by bound), mul_comm]
  gcongr
  · rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
  calc ∑ i ∈ Finset.range (k - m), ((ε₀ : ℝ≥0∞) * 2⁻¹ ^ (m + i)) ^ (q + -d)
    _ = ∑ i ∈ Finset.range (k - m), ((ε₀ : ℝ≥0∞) * 2⁻¹ ^ (m)) ^ (q - d) * (2⁻¹ ^ (q - d)) ^ i := by
      congr with i
      rw [← sub_eq_add_neg, pow_add, ← mul_assoc, ENNReal.mul_rpow_of_nonneg
        _ _ (sub_nonneg_of_le (le_of_lt hdq))]
      congr 1
      rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_mul_natCast, mul_comm]
    _ ≤ (2 * ε₀ * 2⁻¹ ^ m) ^ (q - d) * (2 ^ (q - d) - 1)⁻¹ := ?_
    _ = (2 * ε₀) ^ (q - d) * (2⁻¹ ^ m) ^ (q - d) / (2 ^ (q - d) - 1) := by
      rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg_of_le hdq.le)]
  rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by bound), mul_comm (2 : ℝ≥0∞),
    mul_assoc _ (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞),
    ENNReal.mul_rpow_of_nonneg _ _ (by bound), ENNReal.mul_rpow_of_nonneg _ _ (by bound)]
  simp_rw [mul_assoc]
  gcongr _ * (_ * ?_)
  calc ∑ i ∈ Finset.range (k - m), ((2⁻¹ : ℝ≥0∞) ^ (q - d)) ^ i
    _ ≤ ∑' (i : ℕ), ((2⁻¹ : ℝ≥0∞) ^ (q - d)) ^ i := ENNReal.sum_le_tsum _
    _ = (1 - (2⁻¹ ^ (q - d)))⁻¹ := ENNReal.tsum_geometric _
    _ = (2⁻¹ ^ (q - d) * 2 ^ (q - d) - 2⁻¹ ^ (q - d))⁻¹ := by
      congr
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by bound), ENNReal.inv_mul_cancel]
        <;> simp
    _ = (2⁻¹ ^ (q - d) * (2 ^ (q - d) - 1))⁻¹ := by simp [ENNReal.mul_sub]
    _ = 2 ^ (q - d) * (2 ^ (q - d) - 1)⁻¹ := by
      rw [ENNReal.mul_inv (.inr (by finiteness)) (.inl (by simp)), ENNReal.inv_rpow, inv_inv]
end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

end Together

end ProbabilityTheory


