-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_3_cordon_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:53:08.441567+00:00
-- url     : https://prove2.me/submissions/019c5832-ecad-4b3b-a922-e422269c4ec5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (C : Set N.Path) [DecidablePred (· ∈ C)]
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ (fun ip => if ip ∈ C then 1 else 0) t₁)
    (hx₂ : x₂ ∈ N.WE1 τ (fun ip => if ip ∈ C then 1 else 0) t₂) :
    ∑ ip ∈ Finset.univ.filter (· ∈ C), x₂ ip ≤ ∑ ip ∈ Finset.univ.filter (· ∈ C), x₁ ip := by
  have h := (CarbonPricingTraffic.lemma_4_1 N τ Φ hΦ (fun ip => if ip ∈ C then 1 else 0)
    (fun ip => by split_ifs <;> norm_num) t₁ t₂ ht₁ ht x₁ x₂ hx₁ hx₂).1
  simp only [Inst.G1, ite_mul, one_mul, zero_mul] at h
  rwa [← Finset.sum_filter, ← Finset.sum_filter] at h
