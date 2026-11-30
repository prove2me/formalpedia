-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_generator_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:07:29.557139+00:00
-- url     : https://prove2.me/submissions/b72beb68-0ee0-47a8-ad8e-ca7d96a53ab7

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Theorems.hex_10.hex_3b.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_generator

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    (barycentricSubdivisionLinearMap R X n).hom (chainGenerator R X n σ)
      = ∑ π : Equiv.Perm (Fin (n + 1)),
          permSignCoeff R π • chainGenerator R X n (barycentricSubdivSimplex X n π σ) := by
  rw [barycentricSubdivisionLinearMap_generator]
  rfl
end SphereOddDegree.AffineBarycentricSubdivision
