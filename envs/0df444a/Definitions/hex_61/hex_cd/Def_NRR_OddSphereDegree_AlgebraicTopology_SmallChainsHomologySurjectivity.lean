-- Prove2me | Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:11:23.954257+00:00
-- url     : https://prove2.me/theorems/61cd622b-db44-5304-b847-5bfa82a24c19
-- title:
--   Small Chains Homology Surjectivity
-- statement:
--   Definitions and structural lemmas for Small Chains Homology Surjectivity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChainsHomologySurjectivity.lean

import Mathlib
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
noncomputable def homologyMapInDegree {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) (n : ℕ) : K.homology n → L.homology n :=
  ⇑(HomologicalComplex.homologyMap f n).hom
end SphereOddDegree


