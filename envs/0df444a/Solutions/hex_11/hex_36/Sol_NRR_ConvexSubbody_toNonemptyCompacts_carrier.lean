-- Prove2me | solution 1 for NRR.ConvexSubbody.toNonemptyCompacts_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:06:15.923998+00:00
-- url     : https://prove2.me/submissions/9f9733c0-6934-452d-8cfe-66b6b86dc7da

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology

set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) :
    (C.toNonemptyCompacts : Set Plane) = (C.body : Set Plane) :=
  rfl
end NRR.ConvexSubbody
