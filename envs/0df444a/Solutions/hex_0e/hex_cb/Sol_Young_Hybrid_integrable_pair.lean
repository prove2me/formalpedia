-- Prove2me | solution 1 for Young.Hybrid.integrable_pair
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:32.664615+00:00
-- url     : https://prove2.me/submissions/60e3eb71-b28b-44ac-84f2-4c7cea5cc8e9

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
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

theorem solution {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (j₁ : ι₁) (j₂ : ι₂) (t₁ : ℝ)
    (hK : Continuous fun t₂ ↦ K j₁ t₁ j₂ t₂) :
    Integrable fun t₂ ↦ conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ := by
  have hc : Continuous fun t₂ ↦ conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ :=
    (continuous_const.mul (h₂ j₂).1).mul hK
  refine hc.integrable_of_hasCompactSupport ?_
  exact (h₂ j₂).2.mono fun t ht h0 ↦ ht (by simp only [h0, mul_zero, zero_mul])
