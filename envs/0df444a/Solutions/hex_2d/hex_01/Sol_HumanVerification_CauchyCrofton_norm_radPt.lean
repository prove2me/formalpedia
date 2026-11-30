-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.norm_radPt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:56:47.414305+00:00
-- url     : https://prove2.me/submissions/145f8058-b8b9-4ecd-b236-52884ddd10c1

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_19.hex_74.Thm_HumanVerification_CauchyCrofton_rad_nonneg
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
attribute [local simp] NRR.Geometry.norm_circleVec



set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ (K : Set Point2)) (θ : ℝ) :
    ‖radPt K θ‖ = rad K θ := by
  rw [radPt, norm_smul, norm_circleVec, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (rad_nonneg h0 θ)]
end HumanVerification.CauchyCrofton
