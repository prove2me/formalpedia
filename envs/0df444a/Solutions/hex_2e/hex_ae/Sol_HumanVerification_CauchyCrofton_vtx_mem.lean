-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.vtx_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:56:58.904057+00:00
-- url     : https://prove2.me/submissions/d1fc747f-6a40-4736-b5f0-11eea6b27e00

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Theorems.hex_a0.hex_89.Thm_HumanVerification_CauchyCrofton_radPt_mem


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ (K : Set Point2)) (j : ℤ) :
    vtx K A j ∈ (K : Set Point2) := radPt_mem h0 _
end HumanVerification.CauchyCrofton
