-- Prove2me | Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
-- name    : NRR_SupportFunction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:56:32.957049+00:00
-- url     : https://prove2.me/theorems/b3494b85-4962-5199-ad8d-686ae5209998
-- title:
--   Support Function
-- statement:
--   Definitions and structural lemmas for Support Function, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open scoped RealInnerProductSpace
namespace NRR.Geometry.ConvexBody
noncomputable def supportFn (K : ConvexBody Plane) (u : Plane) : ℝ :=
  supportFunction K u
noncomputable def width (K : ConvexBody Plane) (u : Plane) : ℝ :=
  widthFunction K u
end NRR.Geometry.ConvexBody


