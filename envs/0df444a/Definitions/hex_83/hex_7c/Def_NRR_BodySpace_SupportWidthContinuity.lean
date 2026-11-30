-- Prove2me | Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
-- name    : NRR_BodySpace_SupportWidthContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:44:34.801564+00:00
-- url     : https://prove2.me/theorems/837ceb53-a3d7-53e1-83b8-bbc27cbbd8cf
-- title:
--   Support Width Continuity
-- statement:
--   Definitions and structural lemmas for Support Width Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
namespace NRR.Geometry
namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ConvexBody
end NRR.Geometry
namespace NRR
namespace ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
noncomputable def supportFunction (C : ConvexSubbody K) (u : Plane) : ℝ :=
  sSup ((fun x : Plane => (inner ℝ x u : ℝ)) '' (C.body : Set Plane))
noncomputable def widthFunction (C : ConvexSubbody K) (u : Plane) : ℝ :=
  C.supportFunction u + C.supportFunction (-u)
end ConvexSubbody
namespace BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
end BodySpace
end NRR


