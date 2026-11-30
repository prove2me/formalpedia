-- Prove2me | Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
-- name    : NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T13:03:35.150053+00:00
-- url     : https://prove2.me/theorems/03d2a0f9-83eb-5115-a8bf-cfefde398ec6
-- title:
--   Planar Perimeter Continuity
-- statement:
--   Definitions and structural lemmas for Planar Perimeter Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
set_option autoImplicit true
namespace NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]
def AngleWidthContinuousFamily (K : α → ConvexBody Plane) : Prop :=
  Continuous fun p : α × ℝ => widthFunction (K p.1) (circleVec p.2)
end NRR.Geometry


