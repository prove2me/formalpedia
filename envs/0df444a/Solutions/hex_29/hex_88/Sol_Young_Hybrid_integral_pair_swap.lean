-- Prove2me | solution 1 for Young.Hybrid.integral_pair_swap
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:23:48.959242+00:00
-- url     : https://prove2.me/submissions/2bf6238d-612f-4aea-9561-70511091320f

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Theorems.hex_94.hex_c0.Thm_Young_Hybrid_BetaOK_integrable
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



































theorem integrable_norm_pair {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    (j₁ : ι₁) (j₂ : ι₂) :
    Integrable (fun t : ℝ × ℝ ↦ ‖β₁ j₁ t.1‖ * ‖β₂ j₂ t.2‖) (volume.prod volume) :=
  (h₁.integrable j₁).norm.mul_prod (h₂.integrable j₂).norm











end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

/-- Fubini for one term of `bilForm` with a kernel given by an integral. -/
theorem solution {β₁ : ι₁ → ℝ → ℂ} {β₂ : ι₂ → ℝ → ℂ} (h₁ : BetaOK β₁) (h₂ : BetaOK β₂)
    (Ky : ℝ → ι₁ → ℝ → ι₂ → ℝ → ℂ) (j₁ : ι₁) (j₂ : ι₂)
    (hc : Continuous fun p : ℝ × ℝ × ℝ ↦ Ky p.1 j₁ p.2.1 j₂ p.2.2) {G : ℝ → ℝ}
    (hG : Integrable G) (hb : ∀ y t₁ t₂, ‖Ky y j₁ t₁ j₂ t₂‖ ≤ G y) :
    Integrable (fun p : ℝ × (ℝ × ℝ) ↦ conj (β₁ j₁ p.2.1) * β₂ j₂ p.2.2 * Ky p.1 j₁ p.2.1 j₂ p.2.2)
        (volume.prod (volume.prod volume)) ∧
      Integrable (fun y ↦ ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Ky y j₁ t₁ j₂ t₂) ∧
      ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * ∫ y, Ky y j₁ t₁ j₂ t₂ =
        ∫ y, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * Ky y j₁ t₁ j₂ t₂ := by
  set Φ : ℝ × (ℝ × ℝ) → ℂ := fun p ↦ conj (β₁ j₁ p.2.1) * β₂ j₂ p.2.2 * Ky p.1 j₁ p.2.1 j₂ p.2.2
  have hΦc : Continuous Φ := by
    refine ((Complex.continuous_conj.comp ((h₁ j₁).1.comp (continuous_fst.comp continuous_snd))).mul
      ((h₂ j₂).1.comp (continuous_snd.comp continuous_snd))).mul hc
  have hΦi : Integrable Φ (volume.prod (volume.prod volume)) := by
    refine Integrable.mono' (hG.mul_prod (integrable_norm_pair h₁ h₂ j₁ j₂))
      hΦc.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Φ, norm_mul, Complex.norm_conj]
    have := hb p.1 p.2.1 p.2.2
    have hg : 0 ≤ G p.1 := (norm_nonneg _).trans this
    calc ‖β₁ j₁ p.2.1‖ * ‖β₂ j₂ p.2.2‖ * ‖Ky p.1 j₁ p.2.1 j₂ p.2.2‖
        ≤ ‖β₁ j₁ p.2.1‖ * ‖β₂ j₂ p.2.2‖ * G p.1 := by gcongr
      _ = _ := by ring
  have hfix : ∀ y, Integrable (fun t : ℝ × ℝ ↦ Φ (y, t)) (volume.prod volume) := by
    intro y
    refine Integrable.mono' ((integrable_norm_pair h₁ h₂ j₁ j₂).mul_const (G y))
      (hΦc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Φ, norm_mul, Complex.norm_conj]
    gcongr
    exact hb y t.1 t.2
  refine ⟨hΦi, hΦi.integral_prod_left.congr (Filter.Eventually.of_forall fun y ↦ ?_), ?_⟩
  · exact integral_prod _ (hfix y)
  calc ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * ∫ y, Ky y j₁ t₁ j₂ t₂
      = ∫ t₁, ∫ t₂, ∫ y, Φ (y, (t₁, t₂)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t₁ ↦ ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
        simp only [Φ]
        rw [integral_const_mul]
    _ = ∫ t : ℝ × ℝ, ∫ y, Φ (y, t) ∂volume ∂(volume.prod volume) :=
        (integral_prod (fun t : ℝ × ℝ ↦ ∫ y, Φ (y, t)) hΦi.integral_prod_right).symm
    _ = ∫ y, ∫ t : ℝ × ℝ, Φ (y, t) ∂(volume.prod volume) :=
        (integral_integral_swap (f := fun y t ↦ Φ (y, t)) hΦi).symm
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        exact integral_prod _ (hfix y)
