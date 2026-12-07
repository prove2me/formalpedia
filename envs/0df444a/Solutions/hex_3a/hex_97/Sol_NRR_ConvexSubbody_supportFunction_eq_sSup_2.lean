-- Prove2me | solution 2 for NRR.ConvexSubbody.supportFunction_eq_sSup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:32:45.947119+00:00
-- url     : https://prove2.me/submissions/daf8544b-a38a-4813-b1f1-b0a85ae94492

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_b9.hex_10.Thm_NRR_Geometry_ConvexBody_supportFunction_eq_sSup

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
theorem solution (C : ConvexSubbody K) (u : Plane) :
    C.supportFunction u = sSup ((fun x : Plane => (inner ℝ x u : ℝ)) '' (C.body : Set Plane)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
