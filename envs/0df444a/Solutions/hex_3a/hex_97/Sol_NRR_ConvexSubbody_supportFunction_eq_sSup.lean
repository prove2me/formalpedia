-- Prove2me | solution 1 for NRR.ConvexSubbody.supportFunction_eq_sSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:46:30.775158+00:00
-- url     : https://prove2.me/submissions/3ddb159b-3456-46d7-b451-12f7e9c28376

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) (u : Plane) :
    C.supportFunction u = sSup ((fun x : Plane => (inner ℝ x u : ℝ)) '' (C.body : Set Plane)) :=
  rfl
end NRR.ConvexSubbody
