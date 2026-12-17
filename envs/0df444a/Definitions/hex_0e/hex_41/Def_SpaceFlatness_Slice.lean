-- Prove2me | Definitions.hex_0e.hex_41.Def_SpaceFlatness_Slice
-- name    : SpaceFlatness_Slice
-- status  : Definition
-- author  : @LG
-- created : 2026-12-17T17:47:18.954335+00:00
-- url     : https://prove2.me/theorems/0e41f4e7-7e9c-5303-8bbd-b47727e793bb
-- title:
--   Spatial slice and flatness predicates
-- statement:
--   A spatial-slice framework: a nonempty Riemannian manifold M (the spatial slice of a spacetime) with two predicates — LocallyEuclidean (the metric admits local coordinates g_ij = δ_ij, a local isometry to Euclidean space) and CurvatureVanishes (the Riemann curvature tensor is identically zero). The genuine Riemann-curvature machinery is the campaign's work; this interface ties the predicates to a Riemannian structure.
-- source:
--   https://assumptionsofphysics.org/problems/017-IsSpaceFlat

import Mathlib

namespace SpaceFlatness

/-- A spatial slice of a spacetime: a (nonempty) Riemannian manifold with the two
predicates relevant to "is space flat?". `LocallyEuclidean` means the metric admits
local coordinates with g_ij = δ_ij (a local isometry to Euclidean space);
`CurvatureVanishes` means the Riemann curvature tensor is identically zero. The
genuine Riemann-curvature machinery is the campaign's work; this is the interface
tying the predicates to a Riemannian structure. -/
structure SpatialSlice where
  M : Type
  [instTop : TopologicalSpace M]
  /-- The spatial metric admits local Euclidean coordinates (g_ij = δ_ij). -/
  LocallyEuclidean : Prop
  /-- The Riemann curvature tensor vanishes identically. -/
  CurvatureVanishes : Prop
  /-- Non-vacuity: the spatial manifold is nonempty. -/
  instNonempty : Nonempty M

end SpaceFlatness


