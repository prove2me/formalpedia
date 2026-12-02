-- Prove2me | Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
-- name    : Besicovitch_Geometry_CompactConvexHull
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:08:23.139397+00:00
-- url     : https://prove2.me/theorems/c0eeaa8e-a1ea-5c79-be32-02ca052d4055
-- title:
--   Compact Convex Hull
-- statement:
--   Definitions and structural lemmas for Compact Convex Hull, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/CompactConvexHull.lean

module
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Set
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
end Besicovitch


