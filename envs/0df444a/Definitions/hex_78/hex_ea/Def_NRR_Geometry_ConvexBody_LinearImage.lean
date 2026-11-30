-- Prove2me | Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
-- name    : NRR_Geometry_ConvexBody_LinearImage
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:47:18.859766+00:00
-- url     : https://prove2.me/theorems/78ea9f41-3cc6-587e-91aa-fd35651d56a4
-- title:
--   Linear Image
-- statement:
--   Definitions and structural lemmas for Linear Image, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact

set_option autoImplicit true
namespace NRR.Geometry
namespace ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem continuousLinearEquiv_image_interior (e : E ≃L[ℝ] F) (s : Set E) :
    e '' interior s = interior (e '' s) := by
  have h := (e.toHomeomorph).image_interior s
  rwa [ContinuousLinearEquiv.coe_toHomeomorph] at h
def imageLinearEquiv (K : ConvexBody E) (e : E ≃L[ℝ] F) : ConvexBody F where
  carrier := e '' (K : Set E)
  convex' := K.convex.linear_image (e : E →ₗ[ℝ] F)
  isCompact' := K.isCompact.image e.continuous
  interior_nonempty' := by
    rw [← continuousLinearEquiv_image_interior]
    exact K.interior_nonempty.image e
def preimageLinearEquiv (K : ConvexBody F) (e : E ≃L[ℝ] F) : ConvexBody E :=
  K.imageLinearEquiv e.symm
end ConvexBody
end NRR.Geometry


