-- Prove2me | Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
-- name    : NRR_BodySpace_AreaContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:19:33.05381+00:00
-- url     : https://prove2.me/theorems/bc9882e8-287d-5034-9482-707d3c85d449
-- title:
--   Area Continuity
-- statement:
--   Definitions and structural lemmas for Area Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
namespace NRR
namespace ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
end ConvexSubbody
end NRR


