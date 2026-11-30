-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.radPt_periodic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:59:52.343312+00:00
-- url     : https://prove2.me/submissions/205eae94-0838-411d-953c-73e23e11939c

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_45.hex_9e.Thm_HumanVerification_CauchyCrofton_rad_periodic
import Theorems.hex_1d.hex_17.Thm_NRR_Geometry_circleVec_periodic


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (θ : ℝ) : radPt K (θ + 2 * Real.pi) = radPt K θ := by
  rw [radPt, radPt, rad_periodic, circleVec_periodic θ]
end HumanVerification.CauchyCrofton
