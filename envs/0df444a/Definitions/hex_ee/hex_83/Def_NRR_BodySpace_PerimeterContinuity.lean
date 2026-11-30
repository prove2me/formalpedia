-- Prove2me | Definitions.hex_ee.hex_83.Def_NRR_BodySpace_PerimeterContinuity
-- name    : NRR_BodySpace_PerimeterContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:45:04.728237+00:00
-- url     : https://prove2.me/theorems/ee836c4b-ce4e-536a-a7dc-165bb9126300
-- title:
--   Perimeter Continuity
-- statement:
--   Definitions and structural lemmas for Perimeter Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PerimeterContinuity.lean

import Mathlib
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
set_option autoImplicit true
open Filter Topology
open NRR.Geometry
namespace NRR
namespace BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
end BodySpace
end NRR


