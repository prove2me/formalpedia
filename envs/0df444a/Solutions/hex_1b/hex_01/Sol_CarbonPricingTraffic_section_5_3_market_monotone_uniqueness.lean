-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_monotone_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:19:43.913088+00:00
-- url     : https://prove2.me/submissions/ef2fe92b-fe96-4d4e-8a73-80296a6c5d61

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (B : J → ℝ) (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (hl₁ : ∀ j, 0 ≤ l₁ j) (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g0) l₁)
    (hB₁ : N.Respects (Inst.constExt g0) B x₁)
    (hc₁ : ∀ j, l₁ j * (Inst.totalExt (Inst.constExt g0) j x₁ - B j) = 0)
    (hl₂ : ∀ j, 0 ≤ l₂ j) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g0) l₂)
    (hB₂ : N.Respects (Inst.constExt g0) B x₂)
    (hc₂ : ∀ j, l₂ j * (Inst.totalExt (Inst.constExt g0) j x₂ - B j) = 0) :
    ∑ ip, (τ x₁ ip - τ x₂ ip) * (x₁ ip - x₂ ip) = 0 ∧
    (∀ j, l₂ j * (Inst.totalExt (Inst.constExt g0) j x₁ - B j) = 0) ∧
    (∀ j, l₁ j * (Inst.totalExt (Inst.constExt g0) j x₂ - B j) = 0) ∧
    ((∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
        0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) → x₁ = x₂) := by
  set G : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g0) j x with hG
  have h1 := (lemma_4_1_monotone_costs N τ hmon g0 l₁ l₂ x₁ x₂ hx₁ hx₂).1
  set S := ∑ j, (l₂ j - l₁ j) * (G j x₂ - G j x₁) with hS
  set T := ∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) with hT
  have hTnn : 0 ≤ T := hmon x₂ hx₂.1 x₁ hx₁.1
  set P := ∑ j, l₂ j * (B j - G j x₁) with hP
  set Q := ∑ j, l₁ j * (B j - G j x₂) with hQ
  have hPnn : ∀ j, 0 ≤ l₂ j * (B j - G j x₁) := fun j => mul_nonneg (hl₂ j) (sub_nonneg.2 (hB₁ j))
  have hQnn : ∀ j, 0 ≤ l₁ j * (B j - G j x₂) := fun j => mul_nonneg (hl₁ j) (sub_nonneg.2 (hB₂ j))
  have hSPQ : S = P + Q := by
    rw [hS, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 := hc₁ j
    have e2 := hc₂ j
    simp only [hG] at e1 e2 ⊢
    linear_combination e2 + e1
  have hP0 : P = 0 := by
    have : 0 ≤ P := Finset.sum_nonneg fun j _ => hPnn j
    have : 0 ≤ Q := Finset.sum_nonneg fun j _ => hQnn j
    linarith
  have hQ0 : Q = 0 := by
    have : 0 ≤ P := Finset.sum_nonneg fun j _ => hPnn j
    have : 0 ≤ Q := Finset.sum_nonneg fun j _ => hQnn j
    linarith
  have hT0 : T = 0 := by linarith
  have hTsym : ∑ ip, (τ x₁ ip - τ x₂ ip) * (x₁ ip - x₂ ip) = T :=
    Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨by rw [hTsym, hT0], fun j => ?_, fun j => ?_, fun hstrict => ?_⟩
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hPnn j).1 hP0 j (Finset.mem_univ j)
    simp only [hG] at this ⊢
    linarith
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hQnn j).1 hQ0 j (Finset.mem_univ j)
    simp only [hG] at this ⊢
    linarith
  · by_contra hne
    have := hstrict x₁ hx₁.1 x₂ hx₂.1 hne
    rw [hTsym, hT0] at this
    exact lt_irrefl 0 this
