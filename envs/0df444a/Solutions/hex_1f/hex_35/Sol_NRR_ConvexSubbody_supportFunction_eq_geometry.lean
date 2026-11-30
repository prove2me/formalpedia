-- Prove2me | solution 1 for NRR.ConvexSubbody.supportFunction_eq_geometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:51:39.612158+00:00
-- url     : https://prove2.me/submissions/87f5da4b-ff73-4a76-9717-02a92f78108e

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_3a.hex_97.Thm_NRR_ConvexSubbody_supportFunction_eq_sSup
import Theorems.hex_b9.hex_10.Thm_NRR_Geometry_ConvexBody_supportFunction_eq_sSup


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) (G : Geometry.ConvexBody Plane)
    (h : (C.body : Set Plane) = (G : Set Plane)) (u : Plane) :
    C.supportFunction u = G.supportFunction u := by
  rw [supportFunction_eq_sSup, Geometry.ConvexBody.supportFunction_eq_sSup, h]
end NRR.ConvexSubbody
