-- Prove2me | Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
-- name    : NRR_AreaPerimeter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T13:09:50.527742+00:00
-- url     : https://prove2.me/theorems/e62cae30-5c79-5ced-96e1-0c3541ec3d93
-- title:
--   Area Perimeter
-- statement:
--   Definitions and structural lemmas for Area Perimeter, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
namespace NRR.Geometry.ConvexBody
noncomputable def perimeter (K : ConvexBody Plane) : ℝ :=
  NRR.Geometry.planarPerimeter K
end NRR.Geometry.ConvexBody
namespace NRR.SolidConvexBody
end NRR.SolidConvexBody


