-- Prove2me | solution 1 for DeGiorgi.EllipticCoeff.inv_matMulE_matMulE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:38:53.37217+00:00
-- url     : https://prove2.me/submissions/2493198f-2070-482c-9e39-a923eed0ae51

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_65.hex_97.Thm_DeGiorgi_EllipticCoeff_det_ne_zero_of_coercive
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
theorem _root_.solution {x : AmbientSpace d}
    (hx : ∀ ξ : AmbientSpace d,
      A.lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE (A.a x) ξ⟫_ℝ)
    (ξ : AmbientSpace d) :
    matMulE ((A.a x)⁻¹) (matMulE (A.a x) ξ) = ξ := by
  apply PiLp.ext
  intro i
  have hdet_unit : IsUnit (A.a x).det :=
    (isUnit_iff_ne_zero.2 <| A.det_ne_zero_of_coercive hx)
  simp [matMulE, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec]
end DeGiorgi.EllipticCoeff
