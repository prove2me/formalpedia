-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:38:22.037985+00:00
-- url     : https://prove2.me/submissions/2942341d-db07-4baf-ad4d-f37a88b0fa5b

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (c d : singularChainGroup R X n) :
    (barycentricSubdivisionLinearMap R X n).hom (c + d)
      = (barycentricSubdivisionLinearMap R X n).hom c
        + (barycentricSubdivisionLinearMap R X n).hom d := by
  exact map_add (barycentricSubdivisionLinearMap R X n).hom c d
end SphereOddDegree.AffineBarycentricSubdivision
