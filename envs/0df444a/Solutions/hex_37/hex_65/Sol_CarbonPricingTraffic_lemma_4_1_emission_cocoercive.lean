-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_emission_cocoercive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:25:56.271131+00:00
-- url     : https://prove2.me/submissions/50f43f3e-c51e-4050-bf4f-e7f72cbf115d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂) :
    μ * ∑ j, (Inst.totalExt (Inst.constExt g) j x₂ - Inst.totalExt (Inst.constExt g) j x₁) ^ 2 ≤
      (∑ j, ∑ ip, g j ip ^ 2) *
        -∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g) j x₂ -
          Inst.totalExt (Inst.constExt g) j x₁) := by
  have h1 := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g l₁ l₂ x₁ x₂ hx₁ hx₂).1
  set E := ∑ ip, (x₂ ip - x₁ ip) ^ 2 with hE
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  have hd : ∀ j, Inst.totalExt (Inst.constExt g) j x₂ - Inst.totalExt (Inst.constExt g) j x₁ =
      ∑ ip, g j ip * (x₂ ip - x₁ ip) := by
    intro j
    simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
  have hcs : ∀ j, (Inst.totalExt (Inst.constExt g) j x₂ - Inst.totalExt (Inst.constExt g) j x₁) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * E := by
    intro j
    rw [hd j]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsum : ∑ j, (Inst.totalExt (Inst.constExt g) j x₂ - Inst.totalExt (Inst.constExt g) j x₁) ^ 2 ≤
      C * E := by
    calc ∑ j, (Inst.totalExt (Inst.constExt g) j x₂ - Inst.totalExt (Inst.constExt g) j x₁) ^ 2
        ≤ ∑ j, (∑ ip, g j ip ^ 2) * E := Finset.sum_le_sum fun j _ => hcs j
      _ = C * E := by rw [hC, Finset.sum_mul]
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ip _ => sq_nonneg _
  calc μ * ∑ j, (Inst.totalExt (Inst.constExt g) j x₂ - Inst.totalExt (Inst.constExt g) j x₁) ^ 2
      ≤ μ * (C * E) := mul_le_mul_of_nonneg_left hsum hμ.le
    _ = C * (μ * E) := by ring
    _ ≤ C * -∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g) j x₂ -
          Inst.totalExt (Inst.constExt g) j x₁) := mul_le_mul_of_nonneg_left h1 hC0
