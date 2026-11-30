-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.rad_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:09:28.80892+00:00
-- url     : https://prove2.me/submissions/8275ead8-5039-41cc-86dc-23ee87e42399

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_84.hex_a9.Thm_HumanVerification_CauchyCrofton_rad_mem_radSet

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ (K : Set Point2)) (θ : ℝ) : 0 ≤ rad K θ :=
  (rad_mem_radSet h0 θ).1
end HumanVerification.CauchyCrofton
