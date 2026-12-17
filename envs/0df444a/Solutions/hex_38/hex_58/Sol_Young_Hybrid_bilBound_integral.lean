-- Prove2me | solution 1 for Young.Hybrid.bilBound_integral
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:27:52.262479+00:00
-- url     : https://prove2.me/submissions/0fddc51f-9dc0-4533-90b1-fbd5b1608d99

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Theorems.hex_29.hex_88.Thm_Young_Hybrid_integral_pair_swap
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

























variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}















































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

/-- **Integral layer**: a kernel `K = ∫ K_y dy` with `BilBound (K_y) (B y)`. -/
theorem solution (Ky : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ) {K : ι₁ → ℝ → ι₂ → ℝ → ℂ}
    (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = ∫ y, Ky y j₁ t₁ j₂ t₂)
    (hc : ∀ j₁ j₂, Continuous fun p : ℝ × ℝ × ℝ ↦ Ky p.1 j₁ p.2.1 j₂ p.2.2) {G : ℝ → ℝ}
    (hG : Integrable G) (hb : ∀ y j₁ t₁ j₂ t₂, ‖Ky y j₁ t₁ j₂ t₂‖ ≤ G y) {B : ℝ → ℝ}
    (hB : Integrable B) (h : ∀ y, BilBound J₁ J₂ S₁ S₂ (Ky y) (B y)) :
    BilBound J₁ J₂ S₁ S₂ K (∫ y, B y) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  have hs := fun j₁ j₂ ↦ integral_pair_swap h₁ h₂ Ky j₁ j₂ (hc j₁ j₂) hG (hb · j₁ · j₂ ·)
  have e : bilForm J₁ J₂ K β₁ β₂ = ∫ y, bilForm J₁ J₂ (Ky y) β₁ β₂ := by
    unfold bilForm
    simp_rw [hK]
    rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ (hs j₁ j₂).2.1]
    refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum _ fun j₂ _ ↦ (hs j₁ j₂).2.1]
    exact sum_congr rfl fun j₂ _ ↦ (hs j₁ j₂).2.2
  rw [e]
  have hn : ∀ y, ‖bilForm J₁ J₂ (Ky y) β₁ β₂‖ ≤ B y * (bnrm J₁ β₁ * bnrm J₂ β₂) := fun y ↦ by
    rw [← mul_assoc]; exact h y β₁ β₂ h₁' h₂'
  refine (norm_integral_le_of_norm_le (hB.mul_const _) (Filter.Eventually.of_forall hn)).trans ?_
  rw [integral_mul_const, mul_assoc]
