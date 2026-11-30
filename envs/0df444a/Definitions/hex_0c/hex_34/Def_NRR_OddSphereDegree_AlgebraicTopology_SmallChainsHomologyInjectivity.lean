-- Prove2me | Definitions.hex_0c.hex_34.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologyInjectivity
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologyInjectivity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:12:15.536629+00:00
-- url     : https://prove2.me/theorems/0c348678-d32a-5f86-a8b8-439e5a4c61e0
-- title:
--   Small Chains Homology Injectivity
-- statement:
--   Definitions and structural lemmas for Small Chains Homology Injectivity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologyInjectivity.lean

import Mathlib
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_74.hex_1d.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionHomotopySmall
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
end SphereOddDegree


