-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.radPt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:23.963167+00:00
-- url     : https://prove2.me/submissions/d60300db-6937-4d36-ab44-d72b4f8d739f

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_28.hex_e9.Thm_HumanVerification_CauchyCrofton_rad_pos
import Theorems.hex_2d.hex_01.Thm_HumanVerification_CauchyCrofton_norm_radPt
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (θ : ℝ) :
    radPt K θ ≠ 0 := by
  intro h
  have := norm_radPt (interior_subset h0) θ
  rw [h, norm_zero] at this
  exact absurd this.symm (rad_pos h0 θ).ne'
end HumanVerification.CauchyCrofton
