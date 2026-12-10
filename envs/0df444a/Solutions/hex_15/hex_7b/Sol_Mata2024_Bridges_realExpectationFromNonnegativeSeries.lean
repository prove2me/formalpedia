-- Prove2me | solution 1 for Mata2024.Bridges.realExpectationFromNonnegativeSeries
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:44:05.712524+00:00
-- url     : https://prove2.me/submissions/c12d7c67-dfa4-4b28-b3aa-620fd71f6b5d

import Mathlib
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem solution {A Ω : Type} [MeasurableSpace A] [MeasurableSpace Ω]
    (μ : Measure A) (P : Measure Ω) (g : A → ℝ≥0∞) (hg : AEMeasurable g μ)
    (F : ℕ → Ω → ℝ) (hF : ∀ n, Integrable (F n) P)
    (hFn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ F n ω)
    (hS : Summable (fun n => ∫ ω,F n ω ∂P))
    (hE : (∫⁻ z,g z ∂μ) = ∑' n, ∫⁻ ω,ENNReal.ofReal (F n ω) ∂P) :
    (∀ᵐ z ∂μ,g z ≠ ⊤) ∧ Integrable (fun z => (g z).toReal) μ ∧
      (∫ z,(g z).toReal ∂μ) = ∑' n,∫ ω,F n ω ∂P := by
  have h₀ (n : ℕ) : (∫⁻ ω,ENNReal.ofReal (F n ω) ∂P) =
      ENNReal.ofReal (∫ ω,F n ω ∂P) := by
    exact (ofReal_integral_eq_lintegral_ofReal (hF n) (hFn n)).symm
  have h₁ : (∫⁻ z,g z ∂μ) = ENNReal.ofReal (∑' n,∫ ω,F n ω ∂P) := by
    rw [hE]
    simp_rw [h₀]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg_of_ae (hFn n)) hS).symm
  have hne : (∫⁻ z,g z ∂μ) ≠ ⊤ := h₁.trans_ne ENNReal.ofReal_ne_top
  have hz : ∀ᵐ z ∂μ,g z < ⊤ := ae_lt_top' hg hne
  refine ⟨hz.mono (fun _ h => h.ne),integrable_toReal_of_lintegral_ne_top hg hne,?_⟩
  rw [integral_toReal hg hz,h₁,ENNReal.toReal_ofReal]
  exact tsum_nonneg (fun n => integral_nonneg_of_ae (hFn n))
