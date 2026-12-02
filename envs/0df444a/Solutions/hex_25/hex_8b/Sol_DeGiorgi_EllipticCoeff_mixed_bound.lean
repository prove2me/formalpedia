-- Prove2me | solution 1 for DeGiorgi.EllipticCoeff.mixed_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:42:28.152736+00:00
-- url     : https://prove2.me/submissions/8207bc6b-9c0f-4532-acaa-b52ca0eef81b

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_47.hex_1d.Thm_DeGiorgi_EllipticCoeff_mulVec_sq_le
import Theorems.hex_54.hex_ae.Thm_DeGiorgi_EllipticCoeff_quadratic_upper
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)
namespace DeGiorgi.EllipticCoeff
theorem _root_.solution :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ ξ ζ : AmbientSpace d,
      |⟪ζ, matMulE (A.a x) ξ⟫_ℝ| ≤ A.Λ * ‖ζ‖ * ‖ξ‖ := by
  filter_upwards [A.mulVec_sq_le, A.quadratic_upper] with x hx_mul hx_quad
  intro ξ ζ
  let m : ℝ := ‖matMulE (A.a x) ξ‖
  let nξ : ℝ := ‖ξ‖
  let nζ : ℝ := ‖ζ‖
  have habs : |⟪ζ, matMulE (A.a x) ξ⟫_ℝ| ≤ nζ * m := by
    simpa [m, nζ, mul_comm] using abs_real_inner_le_norm ζ (matMulE (A.a x) ξ)
  have hm_sq : m ^ 2 ≤ A.Λ * ⟪ξ, matMulE (A.a x) ξ⟫_ℝ := by
    simpa [m] using hx_mul ξ
  have hq_upper :
      ⟪ξ, matMulE (A.a x) ξ⟫_ℝ ≤ A.Λ * nξ ^ 2 := by
    simpa [nξ] using hx_quad ξ
  have hm_le : m ≤ A.Λ * nξ := by
    have hm_nonneg : 0 ≤ m := norm_nonneg (matMulE (A.a x) ξ)
    have hnξ_nonneg : 0 ≤ nξ := norm_nonneg ξ
    have hrhs_nonneg : 0 ≤ A.Λ * nξ := mul_nonneg A.Λ_nonneg hnξ_nonneg
    have hm_sq_upper : m ^ 2 ≤ (A.Λ * nξ) ^ 2 := by
      nlinarith [hm_sq, hq_upper, A.Λ_nonneg]
    exact (sq_le_sq₀ hm_nonneg hrhs_nonneg).1 hm_sq_upper
  have hnζ_nonneg : 0 ≤ nζ := norm_nonneg ζ
  calc
    |⟪ζ, matMulE (A.a x) ξ⟫_ℝ| ≤ nζ * m := habs
    _ ≤ nζ * (A.Λ * nξ) := by
      exact mul_le_mul_of_nonneg_left hm_le hnζ_nonneg
    _ = A.Λ * ‖ζ‖ * ‖ξ‖ := by
      ring
end DeGiorgi.EllipticCoeff
