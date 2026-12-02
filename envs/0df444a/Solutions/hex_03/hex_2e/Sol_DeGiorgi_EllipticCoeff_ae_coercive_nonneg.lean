-- Prove2me | solution 1 for DeGiorgi.EllipticCoeff.ae_coercive_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:37:43.233446+00:00
-- url     : https://prove2.me/submissions/b21c4a2c-dea6-486e-982f-af4316386d2b

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Theorems.hex_00.hex_46.Thm_DeGiorgi_EllipticCoeff_lam_nonneg

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)
namespace DeGiorgi.EllipticCoeff
theorem _root_.solution :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ ξ : AmbientSpace d,
      0 ≤ ⟪ξ, matMulE (A.a x) ξ⟫_ℝ := by
  filter_upwards [A.coercive] with x hx
  intro ξ
  have hnonneg : 0 ≤ A.lam * ‖ξ‖ ^ 2 := by
    exact mul_nonneg A.lam_nonneg (sq_nonneg ‖ξ‖)
  exact le_trans hnonneg (hx ξ)
end DeGiorgi.EllipticCoeff
