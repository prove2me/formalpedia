-- Prove2me | solution 1 for FiniteEnergyPlane.dbar_conj_comp_inv_conj
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T17:07:12.060543+00:00
-- url     : https://prove2.me/submissions/6a2a3f64-9ecb-4859-8ec5-442764ca6542

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv



namespace FiniteEnergyPlane

open Complex

/-- Let `w : ℂ → ℂ` be real-differentiable at `(conj z)⁻¹`, `z ≠ 0`. Then
`G ζ = conj (w ((conj ζ)⁻¹))` is real-differentiable at `z` and
`∂ₛG(z) + i ∂ₜG(z) = -((conj z)⁻¹)² · conj (∂ₛw + i ∂ₜw)((conj z)⁻¹)`. -/
theorem dbar_conj_comp_inv_conj_aux (w : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hw : DifferentiableAt ℝ w (starRingEnd ℂ z)⁻¹) :
    DifferentiableAt ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z ∧
      fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z 1 +
          I * fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z I =
        -((starRingEnd ℂ z)⁻¹) ^ 2 *
          starRingEnd ℂ (fderiv ℝ w (starRingEnd ℂ z)⁻¹ 1 +
            I * fderiv ℝ w (starRingEnd ℂ z)⁻¹ I) := by
  set u : ℂ := starRingEnd ℂ z with hu
  have hu0 : u ≠ 0 := by simpa [u] using hz
  have hconj : HasFDerivAt (fun ζ : ℂ => starRingEnd ℂ ζ) (conjCLE.toContinuousLinearMap) z :=
    conjCLE.toContinuousLinearMap.hasFDerivAt
  have hinv : HasFDerivAt (fun ζ : ℂ => ζ⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(u ^ 2)⁻¹)).restrictScalars ℝ) u :=
    (hasDerivAt_inv hu0).hasFDerivAt.restrictScalars ℝ
  set L := fderiv ℝ w u⁻¹
  have hwL : HasFDerivAt w L u⁻¹ := hw.hasFDerivAt
  have hσ := hinv.comp z hconj
  have hG := (conjCLE.toContinuousLinearMap.hasFDerivAt).comp z (hwL.comp z hσ)
  have hG' : HasFDerivAt (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹))
      (conjCLE.toContinuousLinearMap.comp (L.comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(u ^ 2)⁻¹)).restrictScalars ℝ).comp
          conjCLE.toContinuousLinearMap))) z := hG
  refine ⟨hG'.differentiableAt, ?_⟩
  rw [hG'.fderiv]
  have hx : ∀ x : ℂ, L x = x.re • L 1 + x.im • L I := by
    intro x
    conv_lhs => rw [← Complex.re_add_im x]
    rw [show (x.re : ℂ) + x.im * I = x.re • (1 : ℂ) + x.im • I by simp [Complex.real_smul],
      map_add, map_smul, map_smul]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, map_one, Complex.conj_I]
  rw [hx ((1:ℂ) • -(u ^ 2)⁻¹), hx (-I • -(u ^ 2)⁻¹)]
  have hc : (u⁻¹) ^ 2 = (u ^ 2)⁻¹ := by rw [inv_pow]
  rw [hc]
  generalize L 1 = A
  generalize L I = B
  generalize (u ^ 2)⁻¹ = c
  apply Complex.ext <;>
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
    ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Complex

theorem solution (w : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hw : DifferentiableAt ℝ w (starRingEnd ℂ z)⁻¹) :
    DifferentiableAt ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z ∧
      fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z 1 +
          I * fderiv ℝ (fun ζ => starRingEnd ℂ (w (starRingEnd ℂ ζ)⁻¹)) z I =
        -((starRingEnd ℂ z)⁻¹) ^ 2 *
          starRingEnd ℂ (fderiv ℝ w (starRingEnd ℂ z)⁻¹ 1 +
            I * fderiv ℝ w (starRingEnd ℂ z)⁻¹ I) :=
  dbar_conj_comp_inv_conj_aux w z hz hw
