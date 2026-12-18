-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_strongly_monotone_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:13:39.494365+00:00
-- url     : https://prove2.me/submissions/4a2e9439-4439-4a62-b13e-1e24fa2faa63

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂) :
    μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤
        -∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
          Inst.totalExt (Inst.constExt g0) j x₁) ∧
      μ ^ 2 * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤ ∑ ip, (∑ j, (l₂ j - l₁ j) * g0 j ip) ^ 2 := by
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x hx y hy
    exact le_trans (mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hsm x hx y hy)
  have L := (lemma_4_1_monotone_costs N τ hmon g0 l₁ l₂ x₁ x₂ hx₁ hx₂).1
  have hs := hsm x₂ hx₂.1 x₁ hx₁.1
  have e : ∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
      Inst.totalExt (Inst.constExt g0) j x₁) =
      ∑ ip, (∑ j, (l₂ j - l₁ j) * g0 j ip) * (x₂ ip - x₁ ip) := by
    simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : μ * ∑ ip, (x₂ ip - x₁ ip) ^ 2 ≤
      -∑ j, (l₂ j - l₁ j) * (Inst.totalExt (Inst.constExt g0) j x₂ -
        Inst.totalExt (Inst.constExt g0) j x₁) := by linarith
  refine ⟨h1, ?_⟩
  rw [e] at h1
  set S := ∑ ip, (x₂ ip - x₁ ip) ^ 2 with hS
  set C := ∑ ip, (∑ j, (l₂ j - l₁ j) * g0 j ip) ^ 2 with hC
  set P := ∑ ip, (∑ j, (l₂ j - l₁ j) * g0 j ip) * (x₂ ip - x₁ ip) with hP
  have hCS : P ^ 2 ≤ C * S := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hμS : 0 ≤ μ * S := mul_nonneg hμ.le hS0
  have hsq : (μ * S) ^ 2 ≤ C * S := by
    have : (μ * S) ^ 2 ≤ P ^ 2 := by nlinarith
    linarith
  rcases hS0.lt_or_eq with hpos | hz
  · have : μ ^ 2 * S * S ≤ C * S := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  · rw [← hz]; simpa using hC0
