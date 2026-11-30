-- Prove2me | Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
-- name    : NRR_BodySpace_BoundaryNull
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:57:15.587972+00:00
-- url     : https://prove2.me/theorems/11e5bb2d-692a-4c30-9a90-c0a4e3c67306
-- title:
--   Boundary Null
-- statement:
--   Definitions and structural lemmas for Boundary Null, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/BoundaryNull.lean

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
namespace NRR
namespace ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
end ConvexSubbody
end NRR


