-- Prove2me | solution 1 for NRR.ConvexSubbody.inner_le_supportFunction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:46:47.279177+00:00
-- url     : https://prove2.me/submissions/891ecf6a-e517-4453-9d9d-9ddc8ee2ba17

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_78.hex_cc.Thm_NRR_ConvexSubbody_inner_image_bddAbove

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) {x u : Plane}
    (hx : x ∈ (C.body : Set Plane)) :
    (inner ℝ x u : ℝ) ≤ C.supportFunction u :=
  le_csSup (C.inner_image_bddAbove u) ⟨x, hx, rfl⟩
end NRR.ConvexSubbody
