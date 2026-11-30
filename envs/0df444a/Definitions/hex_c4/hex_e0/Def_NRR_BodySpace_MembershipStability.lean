-- Prove2me | Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
-- name    : NRR_BodySpace_MembershipStability
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:14:03.15956+00:00
-- url     : https://prove2.me/theorems/c4e08a45-7506-5b75-96c2-f6cc2ce10c42
-- title:
--   Membership Stability
-- statement:
--   Definitions and structural lemmas for Membership Stability, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
namespace NRR
namespace ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
end ConvexSubbody
end NRR


