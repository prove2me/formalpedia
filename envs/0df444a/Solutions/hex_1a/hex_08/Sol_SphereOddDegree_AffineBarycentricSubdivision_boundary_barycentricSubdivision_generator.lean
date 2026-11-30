-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.boundary_barycentricSubdivision_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:36:45.922702+00:00
-- url     : https://prove2.me/submissions/1199b24c-b1f2-44d4-89e0-8c9771ce1378

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Mathlib
import Definitions.hex_42.hex_ae.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryChainMap
import Theorems.hex_10.hex_3b.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_generator
import Theorems.hex_64.hex_41.Thm_SphereOddDegree_AffineBarycentricSubdivision_expandedBarycentricBoundaryCancellation


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (singularBoundary R X n).hom
        ((barycentricSubdivisionLinearMap R X (n + 1)).hom (chainGenerator R X (n + 1) σ))
      =
    (barycentricSubdivisionLinearMap R X n).hom
        ((singularBoundary R X n).hom (chainGenerator R X (n + 1) σ)) := by
  rw [barycentricSubdivisionLinearMap_generator]
  exact expandedBarycentricBoundaryCancellation R X n σ
end SphereOddDegree.AffineBarycentricSubdivision
