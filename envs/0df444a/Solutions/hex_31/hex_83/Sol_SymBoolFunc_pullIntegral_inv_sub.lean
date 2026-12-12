-- Prove2me | solution 1 for SymBoolFunc.pullIntegral_inv_sub
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:51:01.480257+00:00
-- url     : https://prove2.me/submissions/f10b83aa-03a2-4d4d-b4c2-5aab1c893625

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Theorems.hex_7a.hex_62.Thm_SymBoolFunc_rectIntegral_inv_sub

section

namespace SymBoolFunc

open Complex Set intervalIntegral

open scoped Interval Real

theorem rectIntegral_eq_zero {f : ℂ → ℂ} {z w : ℂ}
    (hf : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : rectIntegral f z w = 0 := by
  have := integral_boundary_rect_eq_zero_of_differentiableOn f z w hf
  simpa [rectIntegral, smul_eq_mul] using this

theorem mem_rectBdry_bot {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + z.im * I ∈ rectBdry z w := Or.inl ⟨Or.inl (by simp), by simpa using hx⟩

theorem mem_rectBdry_top {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + w.im * I ∈ rectBdry z w := Or.inl ⟨Or.inr (by simp), by simpa using hx⟩

theorem mem_rectBdry_right {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (w.re : ℂ) + y * I ∈ rectBdry z w := Or.inr ⟨Or.inr (by simp), by simpa using hy⟩

theorem mem_rectBdry_left {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (z.re : ℂ) + y * I ∈ rectBdry z w := Or.inr ⟨Or.inl (by simp), by simpa using hy⟩

theorem rectBdry_subset {z w : ℂ} : rectBdry z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  intro ζ hζ
  rcases hζ with ⟨h | h, hr⟩ | ⟨h | h, hi⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact left_mem_uIcc⟩
  · exact ⟨hr, show ζ.im ∈ [[z.im, w.im]] by rw [h]; exact right_mem_uIcc⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact left_mem_uIcc, hi⟩
  · exact ⟨show ζ.re ∈ [[z.re, w.re]] by rw [h]; exact right_mem_uIcc, hi⟩

theorem intervalIntegrable_bot {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun x : ℝ ↦ f (x + z.im * I)) MeasureTheory.volume z.re w.re :=
  (hf.comp (by fun_prop) fun _ hx ↦ mem_rectBdry_bot hx).intervalIntegrable

theorem intervalIntegrable_top {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun x : ℝ ↦ f (x + w.im * I)) MeasureTheory.volume z.re w.re :=
  (hf.comp (by fun_prop) fun _ hx ↦ mem_rectBdry_top hx).intervalIntegrable

theorem intervalIntegrable_right {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun y : ℝ ↦ f (w.re + y * I)) MeasureTheory.volume z.im w.im :=
  (hf.comp (by fun_prop) fun _ hy ↦ mem_rectBdry_right hy).intervalIntegrable

theorem intervalIntegrable_left {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w)) :
    IntervalIntegrable (fun y : ℝ ↦ f (z.re + y * I)) MeasureTheory.volume z.im w.im :=
  (hf.comp (by fun_prop) fun _ hy ↦ mem_rectBdry_left hy).intervalIntegrable

theorem rectIntegral_congr {f g : ℂ → ℂ} {z w : ℂ} (h : ∀ ζ ∈ rectBdry z w, f ζ = g ζ) :
    rectIntegral f z w = rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_congr fun x hx ↦ h _ (mem_rectBdry_bot hx),
    integral_congr fun x hx ↦ h _ (mem_rectBdry_top hx),
    integral_congr fun y hy ↦ h _ (mem_rectBdry_right hy),
    integral_congr fun y hy ↦ h _ (mem_rectBdry_left hy)]

theorem rectIntegral_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectBdry z w))
    (hg : ContinuousOn g (rectBdry z w)) :
    rectIntegral (fun ζ ↦ f ζ + g ζ) z w = rectIntegral f z w + rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_add (intervalIntegrable_bot hf) (intervalIntegrable_bot hg),
    integral_add (intervalIntegrable_top hf) (intervalIntegrable_top hg),
    integral_add (intervalIntegrable_right hf) (intervalIntegrable_right hg),
    integral_add (intervalIntegrable_left hf) (intervalIntegrable_left hg)]
  ring

theorem InRect.not_mem_bdry {z w ζ : ℂ} (h : InRect z w ζ) : ζ ∉ rectBdry z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rintro (⟨h | h, -⟩ | ⟨h | h, -⟩) <;> linarith

theorem InRect.mem_rectSet {z w ζ : ℂ} (h : InRect z w ζ) : ζ ∈ rectSet z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_⟩
  · change ζ.re ∈ [[z.re, w.re]]
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨h1.le, h2.le⟩
  · change ζ.im ∈ [[z.im, w.im]]
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨h3.le, h4.le⟩

section Pull

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

/-- The winding number of `Γ` about an inside point is one. -/
theorem pullIntegral_inv_sub__sol (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hR : rectSet z w ⊆ U) {c : ℂ} (hc : IsInsidePt φ z w c) :
    pullIntegral φ (fun ξ ↦ (ξ - c)⁻¹) z w = 2 * π * I := by
  obtain ⟨ζc, hin, hφc, hd, hne⟩ := hc
  set ψ := dslope φ ζc with hψ
  have hψU : DifferentiableOn ℂ ψ U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds (hR hin.mem_rectSet))).mpr hφ
  have hfac : ∀ ζ, φ ζ - c = (ζ - ζc) * ψ ζ := by
    intro ζ; rw [← hφc, ← sub_smul_dslope φ ζc ζ, smul_eq_mul]
  have hψne : ∀ ζ ∈ rectSet z w, ψ ζ ≠ 0 := by
    intro ζ hζ
    by_cases h : ζ = ζc
    · rw [h, hψ, dslope_same]; exact hd
    · intro h0
      apply hne ζ hζ h
      rw [← sub_eq_zero, hfac, h0, mul_zero]
  have hderiv : ∀ ζ ∈ U, deriv φ ζ = ψ ζ + (ζ - ζc) * deriv ψ ζ := by
    intro ζ hζ
    have hψd : HasDerivAt ψ (deriv ψ ζ) ζ :=
      (hψU.differentiableAt (hU.mem_nhds hζ)).hasDerivAt
    have h1 : HasDerivAt (fun ξ ↦ (ξ - ζc) * ψ ξ + c) (1 * ψ ζ + (ζ - ζc) * deriv ψ ζ) ζ :=
      (((hasDerivAt_id ζ).sub_const ζc).mul hψd).add_const c
    have h2 : (fun ξ ↦ (ξ - ζc) * ψ ξ + c) = φ := by
      funext ξ; have := hfac ξ; linear_combination -this
    rw [h2] at h1
    rw [h1.deriv]; ring
  have hcont1 : ContinuousOn (fun ζ ↦ (ζ - ζc)⁻¹) (rectBdry z w) :=
    ContinuousOn.inv₀ (by fun_prop) fun ζ hζ h ↦ hin.not_mem_bdry (sub_eq_zero.mp h ▸ hζ)
  have hdψ : DifferentiableOn ℂ (deriv ψ) U := hψU.deriv hU
  have hcont2 : ContinuousOn (fun ζ ↦ deriv ψ ζ / ψ ζ) (rectBdry z w) :=
    ((hdψ.continuousOn.mono (rectBdry_subset.trans hR)).div
      (hψU.continuousOn.mono (rectBdry_subset.trans hR))) fun ζ hζ ↦
        hψne ζ (rectBdry_subset hζ)
  have hcongr : ∀ ζ ∈ rectBdry z w, (ζ - c)⁻¹ = (ζ - c)⁻¹ := fun _ _ ↦ rfl
  unfold pullIntegral
  rw [rectIntegral_congr (g := fun ζ ↦ (ζ - ζc)⁻¹ + deriv ψ ζ / ψ ζ) fun ζ hζ ↦ ?_,
    rectIntegral_add hcont1 hcont2, rectIntegral_inv_sub hin.1 hin.2.1 hin.2.2.1 hin.2.2.2,
    rectIntegral_eq_zero (f := fun ζ ↦ deriv ψ ζ / ψ ζ), add_zero]
  · intro ζ hζ
    exact ((hdψ.mono hR) ζ hζ).div ((hψU.mono hR) ζ hζ) (hψne ζ hζ)
  · have hζU := hR (rectBdry_subset hζ)
    have hζc : ζ - ζc ≠ 0 := fun h ↦ hin.not_mem_bdry (sub_eq_zero.mp h ▸ hζ)
    have hψζ := hψne ζ (rectBdry_subset hζ)
    simp only
    rw [hfac, hderiv ζ hζU]
    field_simp

end Pull

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.pullIntegral_inv_sub__sol := @SymBoolFunc.pullIntegral_inv_sub__sol
