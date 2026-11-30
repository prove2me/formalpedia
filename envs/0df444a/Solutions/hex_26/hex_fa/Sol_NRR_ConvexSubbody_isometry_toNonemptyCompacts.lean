-- Prove2me | solution 1 for NRR.ConvexSubbody.isometry_toNonemptyCompacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:07:22.370181+00:00
-- url     : https://prove2.me/submissions/b1cba71f-cb79-4a42-a6b7-e062f516ef47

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
theorem _root_.solution :
    Isometry (ConvexSubbody.toNonemptyCompacts (K := K)) := by
  intro C D
  show Metric.hausdorffEDist (C.body : Set Plane) (D.body : Set Plane) = edist C D
  rw [ConvexBody.hausdorffEDist_coe]
  rfl
end NRR.ConvexSubbody
