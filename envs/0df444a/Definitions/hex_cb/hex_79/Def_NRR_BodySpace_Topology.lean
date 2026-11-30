-- Prove2me | Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
-- name    : NRR_BodySpace_Topology
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:01:16.751565+00:00
-- url     : https://prove2.me/theorems/cb79e277-6e79-50e4-9b64-710c50a7285a
-- title:
--   Topology
-- statement:
--   Definitions and structural lemmas for Topology, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_7b.hex_39.Thm_NRR_ConvexSubbody_nonempty
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty

set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
namespace NRR
namespace ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
noncomputable instance instMetricSpace : MetricSpace (ConvexSubbody K) :=
  inferInstanceAs
    (MetricSpace {C : _root_.ConvexBody Plane // (C : Set Plane) ⊆ (K : Set Plane)})
instance instT2Space : T2Space (ConvexSubbody K) := inferInstance
def toNonemptyCompacts (C : ConvexSubbody K) : TopologicalSpace.NonemptyCompacts Plane :=
  ⟨⟨(C.body : Set Plane), C.isCompact⟩, C.nonempty⟩
end ConvexSubbody
end NRR


