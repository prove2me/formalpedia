-- Prove2me | Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
-- name    : NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T13:55:23.095875+00:00
-- url     : https://prove2.me/theorems/5027446c-274c-5957-b019-e17e2330b8d9
-- title:
--   Barycentric Subdivision Chain Map
-- statement:
--   Definitions and structural lemmas for Barycentric Subdivision Chain Map, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionChainMap.lean

import Definitions.hex_42.hex_ae.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryChainMap
import Mathlib
import Theorems.hex_6d.hex_b7.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_commutes_boundary

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
noncomputable abbrev singularChainComplex (R : Type) [CommRing R] (X : TopCat.{0}) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj X
noncomputable def barycentricSubdivisionChainMap
    (R : Type) [CommRing R] (X : TopCat.{0}) :
    singularChainComplex R X ⟶ singularChainComplex R X where
  f n := barycentricSubdivisionLinearMap R X n
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    exact barycentricSubdivisionLinearMap_commutes_boundary R X j
end AffineBarycentricSubdivision
end SphereOddDegree


