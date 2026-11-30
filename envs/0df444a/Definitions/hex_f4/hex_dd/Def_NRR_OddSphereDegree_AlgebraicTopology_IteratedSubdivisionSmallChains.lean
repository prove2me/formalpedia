-- Prove2me | Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
-- name    : NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:10:23.749548+00:00
-- url     : https://prove2.me/theorems/f4dda61d-1968-5d54-b960-e2dc3ada9d1f
-- title:
--   Iterated Subdivision Small Chains
-- statement:
--   Definitions and structural lemmas for Iterated Subdivision Small Chains, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false
end AffineBarycentricSubdivision
end SphereOddDegree


