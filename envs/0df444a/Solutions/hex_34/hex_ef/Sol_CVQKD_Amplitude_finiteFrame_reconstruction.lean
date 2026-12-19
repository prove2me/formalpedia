-- Prove2me | solution 1 for CVQKD.Amplitude.finiteFrame_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:56.060095+00:00
-- url     : https://prove2.me/submissions/e7d5e8f1-2451-438f-9b48-4a04a3643806

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Theorems.hex_ca.hex_9c.Thm_CVQKD_Amplitude_finiteReducing_inverse
import Theorems.hex_b0.hex_44.Thm_CVQKD_Operator_diagonal_rankOne_integral
import Theorems.hex_d0.hex_d3.Thm_CVQKD_Operator_integrable_diagonal_rankOne
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

/-! Finite reducing-subspace reconstruction. No inverse is taken on the
ambient Hilbert space; coefficients are complex and vectors are not normalized. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory Filter ContinuousLinearMap
open CVQKD
open CVQKD.Amplitude
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] {μ : Measure X}

theorem solution [IsFiniteMeasure μ]
    (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (φ : X → H) (hm : AEStronglyMeasurable φ μ)
    (hn : ∀ᵐ x ∂μ, ‖φ x‖ = 1) (τ : H →L[ℂ] H)
    (hτ : τ = ∫ x, InnerProductSpace.rankOne ℂ (φ x) (φ x) ∂μ)
    {c : ℝ} (hc : 0 < c)
    (hcomm : τ ∘L S.starProjection = S.starProjection ∘L τ)
    (hdom : S.starProjection ≤ c • τ) {ψ : H} (hψ : ψ ∈ S) :
    ∃ h : H, h ∈ S ∧ τ h = ψ ∧ ‖h‖ ≤ c * ‖ψ‖ ∧
      Integrable (fun x => inner ℂ (φ x) h) μ ∧
      Integrable (fun x => ‖inner ℂ (φ x) h‖ ^ 2) μ ∧
      Integrable (fun x => inner ℂ (φ x) h • φ x) μ ∧
      (∫ x, inner ℂ (φ x) h • φ x ∂μ) = ψ ∧
      (∫ x, ‖inner ℂ (φ x) h‖ ^ 2 ∂μ) = (inner ℂ h (τ h)).re ∧
      (∫ x, ‖inner ℂ (φ x) h‖ ^ 2 ∂μ) ≤ c * ‖ψ‖ ^ 2 := by
  obtain ⟨h, hs, he, hnorm, hbound⟩ := finiteReducing_inverse S τ hc hcomm hdom hψ
  have hi := CVQKD.Operator.integrable_rankOne_of_norm_one hm hn
  have ha : Integrable (fun x => inner ℂ (φ x) h) μ := by
    apply (integrable_const ‖h‖).mono' (hm.inner aestronglyMeasurable_const)
    filter_upwards [hn] with x hx
    simpa only [hx, one_mul] using norm_inner_le_norm (φ x) h
  have hsq : Integrable (fun x => ‖inner ℂ (φ x) h‖ ^ 2) μ := by
    simpa only [norm_inner_symm h] using CVQKD.Operator.integrable_diagonal_rankOne hi h
  have hv : Integrable (fun x => inner ℂ (φ x) h • φ x) μ :=
    (ContinuousLinearMap.apply ℂ H h).integrable_comp hi
  have hre : (∫ x, inner ℂ (φ x) h • φ x ∂μ) = ψ := by
    rw [← he, hτ, ContinuousLinearMap.integral_apply hi]
    rfl
  have henergy : (∫ x, ‖inner ℂ (φ x) h‖ ^ 2 ∂μ) = (inner ℂ h (τ h)).re := by
    rw [hτ, CVQKD.Operator.diagonal_rankOne_integral hi]
    simp only [norm_inner_symm h]
  exact ⟨h, hs, he, hnorm, ha, hsq, hv, hre, henergy, henergy.le.trans hbound⟩
