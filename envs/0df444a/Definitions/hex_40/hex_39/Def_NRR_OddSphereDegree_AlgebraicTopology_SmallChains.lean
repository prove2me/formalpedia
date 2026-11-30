-- Prove2me | Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SmallChains
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:26:45.715763+00:00
-- url     : https://prove2.me/theorems/40399050-1ea6-5c59-826c-77961b1deb97
-- title:
--   Small Chains
-- statement:
--   Definitions and structural lemmas for Small Chains, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChains.lean

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
noncomputable def smallChainSubmodule
    (R : Type) [CommRing R] (X : TopCat.{0})
    (𝒰 : OpenCoverData X) (n : ℕ) :
    Submodule R (singularChainGroup R X n) :=
  Submodule.span R
    {c | ∃ σ : singularSimplices X n, IsSmallSimplex 𝒰 σ ∧ chainGenerator R X n σ = c}
end SphereOddDegree


