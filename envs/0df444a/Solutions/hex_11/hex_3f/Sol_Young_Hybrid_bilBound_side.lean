-- Prove2me | solution 1 for Young.Hybrid.bilBound_side
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:23:47.711183+00:00
-- url     : https://prove2.me/submissions/1e06a4bb-a216-4d1a-a110-6979902b4815

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Theorems.hex_cc.hex_77.Thm_Young_Hybrid_BetaOK_integrable_sq
import Theorems.hex_ff.hex_10.Thm_Young_Hybrid_BetaOK_mul
import Theorems.hex_74.hex_b7.Thm_Young_Hybrid_bnrm_nonneg
import Mathlib

/-!
# A calculus of bilinear bounds (Theorem 1.5, stage E2)

For finite index sets `J₁, J₂` and a kernel `K(j₁, t₁, j₂, t₂)`, `BilBound J₁ J₂ S₁ S₂ K B` says
`|Σ_{j₁, j₂} ∫∫ \bar β₁(j₁, t₁) β₂(j₂, t₂) K(j₁, t₁, j₂, t₂)| ≤ B ‖β₁‖ ‖β₂‖` for all continuous,
compactly supported `β₁, β₂`. The error terms of the functional-equation side are built from a base
kernel `Σ_c f(c) \bar Λ₁ Λ₂` (bounded by the large sieve, `bilBound_base`) by multiplying with side
factors (`bilBound_side`), finite sums, sums over `d` (`bilBound_tsum`) and integrals
(`bilBound_integral`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*}



















theorem bnrm_mul_le {J : Finset ι} {β ρ : ι → ℝ → ℂ} (h : BetaOK β) {R : ℝ} (hR : 0 ≤ R)
    (hρ : ∀ j t, ‖ρ j t‖ ≤ R) : bnrm J (fun j t ↦ β j t * ρ j t) ≤ R * bnrm J β := by
  unfold bnrm
  rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← integral_const_mul]
  have hm : ∀ t, ‖β j t * ρ j t‖ ^ 2 ≤ R ^ 2 * ‖β j t‖ ^ 2 := fun t ↦ by
    rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hρ j t) 2) (by positivity)
  by_cases hi : Integrable fun t ↦ ‖β j t * ρ j t‖ ^ 2
  · exact integral_mono hi ((h.integrable_sq j).const_mul _) hm
  · rw [integral_undef hi]
    exact integral_nonneg fun t ↦ by positivity





variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}















































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

/-- **Side factors**: `\bar ρ₁(j₁, t₁) ρ₂(j₂, t₂) K` with `|ρᵢ| ≤ Rᵢ`. -/
theorem solution {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B) (hB : 0 ≤ B)
    {ρ₁ : ι₁ → ℝ → ℂ} {ρ₂ : ι₂ → ℝ → ℂ} (hc₁ : ∀ j, Continuous (ρ₁ j))
    (hc₂ : ∀ j, Continuous (ρ₂ j)) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hρ₁ : ∀ j t, ‖ρ₁ j t‖ ≤ R₁) (hρ₂ : ∀ j t, ‖ρ₂ j t‖ ≤ R₂) {T₁ T₂ : Set ℝ}
    (hS₁ : ∀ j t, t ∉ S₁ → t ∈ T₁ → ρ₁ j t = 0) (hS₂ : ∀ j t, t ∉ S₂ → t ∈ T₂ → ρ₂ j t = 0) :
    BilBound J₁ J₂ T₁ T₂ (fun j₁ t₁ j₂ t₂ ↦ conj (ρ₁ j₁ t₁) * ρ₂ j₂ t₂ * K j₁ t₁ j₂ t₂)
      (R₁ * R₂ * B) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  have e : bilForm J₁ J₂ (fun j₁ t₁ j₂ t₂ ↦ conj (ρ₁ j₁ t₁) * ρ₂ j₂ t₂ * K j₁ t₁ j₂ t₂) β₁ β₂ =
      bilForm J₁ J₂ K (fun j t ↦ β₁ j t * ρ₁ j t) (fun j t ↦ β₂ j t * ρ₂ j t) := by
    unfold bilForm
    refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
    simp only [map_mul]; ring
  rw [e]
  have m₁ : BetaIn S₁ fun j t ↦ β₁ j t * ρ₁ j t := ⟨h₁.mul hc₁, fun j t ht ↦ by
    show β₁ j t * ρ₁ j t = 0
    by_cases hT : t ∈ T₁
    · rw [hS₁ j t ht hT, mul_zero]
    · rw [h₁'.2 j t hT, zero_mul]⟩
  have m₂ : BetaIn S₂ fun j t ↦ β₂ j t * ρ₂ j t := ⟨h₂.mul hc₂, fun j t ht ↦ by
    show β₂ j t * ρ₂ j t = 0
    by_cases hT : t ∈ T₂
    · rw [hS₂ j t ht hT, mul_zero]
    · rw [h₂'.2 j t hT, zero_mul]⟩
  refine (h _ _ m₁ m₂).trans ?_
  have n₁ := bnrm_mul_le (J := J₁) h₁ hR₁ hρ₁
  have n₂ := bnrm_mul_le (J := J₂) h₂ hR₂ hρ₂
  have p₁ := bnrm_nonneg J₁ (fun j t ↦ β₁ j t * ρ₁ j t)
  have p₂ := bnrm_nonneg J₂ (fun j t ↦ β₂ j t * ρ₂ j t)
  calc B * bnrm J₁ (fun j t ↦ β₁ j t * ρ₁ j t) * bnrm J₂ (fun j t ↦ β₂ j t * ρ₂ j t)
      ≤ B * (R₁ * bnrm J₁ β₁) * (R₂ * bnrm J₂ β₂) :=
        mul_le_mul (mul_le_mul_of_nonneg_left n₁ hB) n₂ p₂
          (mul_nonneg hB (mul_nonneg hR₁ (bnrm_nonneg _ _)))
    _ = _ := by ring
