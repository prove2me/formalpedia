-- Prove2me | Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
-- name    : NRR_BodySpace_ConvexClosed
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:05:55.59813+00:00
-- url     : https://prove2.me/theorems/4081537e-adfe-5c75-8faf-de84f8836114
-- title:
--   Convex Closed
-- statement:
--   Definitions and structural lemmas for Convex Closed, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/ConvexClosed.lean

import Mathlib
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric Filter Topology EMetric
open NRR.Geometry
namespace NRR
namespace BodySpace
variable {C : ℕ → TopologicalSpace.NonemptyCompacts Plane}
variable {C₀ : TopologicalSpace.NonemptyCompacts Plane}
end BodySpace
end NRR


