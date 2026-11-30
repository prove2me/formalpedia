-- Prove2me | Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
-- name    : NRR_ConvexBody
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:55:03.853276+00:00
-- url     : https://prove2.me/theorems/34a3ee2e-3a5c-4495-93bd-02dadd845196
-- title:
--   Convex Body
-- statement:
--   Definitions and structural lemmas for Convex Body, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty

set_option autoImplicit true
open MeasureTheory
namespace NRR
abbrev E2 := Geometry.Plane
abbrev Body := Geometry.ConvexBody E2
end NRR
namespace NRR.Geometry.ConvexBody
def toMathlib
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : NRR.Geometry.ConvexBody E) :
    _root_.ConvexBody E :=
  ⟨(K : Set E), K.convex, K.isCompact, K.nonempty⟩
end NRR.Geometry.ConvexBody
noncomputable instance instTopologicalSpaceGeometryConvexBody
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace (NRR.Geometry.ConvexBody E) :=
  TopologicalSpace.induced NRR.Geometry.ConvexBody.toMathlib inferInstance
namespace NRR.Geometry.ConvexBody
open MeasureTheory
noncomputable def area (K : ConvexBody Plane) : ℝ :=
  (volume (K : Set Plane)).toReal
def IsSolid (K : ConvexBody Plane) : Prop :=
  (interior (K : Set Plane)).Nonempty
theorem isSolid (K : ConvexBody Plane) : K.IsSolid :=
  K.interior_nonempty
end NRR.Geometry.ConvexBody
namespace NRR
structure SolidConvexBody where
  /-- The underlying convex body. -/
  toConvexBody : Geometry.ConvexBody Geometry.Plane
  /-- The body has nonempty interior. -/
  isSolid : toConvexBody.IsSolid
namespace SolidConvexBody
def ofConvexBody (K : Geometry.ConvexBody Geometry.Plane) : SolidConvexBody :=
  ⟨K, K.isSolid⟩
end SolidConvexBody
end NRR


