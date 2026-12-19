-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_emission_lipschitz_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:49:36.864096+00:00
-- url     : https://prove2.me/submissions/41a1a08f-ca5d-47ec-b1df-724b7ee3ed9d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂) :
    ∀ j, μ ^ 2 * (Inst.totalExt (Inst.constExt g0) j x₂ -
        Inst.totalExt (Inst.constExt g0) j x₁) ^ 2 ≤
      (∑ ip, g0 j ip ^ 2) * ∑ ip, (∑ k, (l₂ k - l₁ k) * g0 k ip) ^ 2 := by
  intro j
  obtain ⟨-, h2⟩ := lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g0 l₁ l₂ x₁ x₂ hx₁ hx₂
  have hG : Inst.totalExt (Inst.constExt g0) j x₂ - Inst.totalExt (Inst.constExt g0) j x₁ =
      ∑ ip, g0 j ip * (x₂ ip - x₁ ip) := by
    simp only [Inst.totalExt, Inst.constExt, mul_sub, Finset.sum_sub_distrib]
  have hcs : (∑ ip, g0 j ip * (x₂ ip - x₁ ip)) ^ 2 ≤
      (∑ ip, g0 j ip ^ 2) * ∑ ip, (x₂ ip - x₁ ip) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hG]
  have hg2 : 0 ≤ ∑ ip, g0 j ip ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc μ ^ 2 * (∑ ip, g0 j ip * (x₂ ip - x₁ ip)) ^ 2
      ≤ μ ^ 2 * ((∑ ip, g0 j ip ^ 2) * ∑ ip, (x₂ ip - x₁ ip) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (∑ ip, g0 j ip ^ 2) * (μ ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2) := by ring
    _ ≤ (∑ ip, g0 j ip ^ 2) * ∑ ip, (∑ k, (l₂ k - l₁ k) * g0 k ip) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 hg2
