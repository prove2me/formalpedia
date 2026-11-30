-- Prove2me | solution 1 for NRR.ConvexSubbody.measurableSet_body
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:26:00.37624+00:00
-- url     : https://prove2.me/submissions/ee691dda-7105-48c2-9723-9c242d898ffb

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) :
    MeasurableSet (C.body : Set Plane) :=
  C.isCompact.isClosed.measurableSet
end NRR.ConvexSubbody
