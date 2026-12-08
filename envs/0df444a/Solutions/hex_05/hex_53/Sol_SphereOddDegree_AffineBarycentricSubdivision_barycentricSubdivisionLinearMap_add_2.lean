-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:46:48.702477+00:00
-- url     : https://prove2.me/submissions/1da84582-1813-45d0-b66c-7b430da1a550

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
theorem solution (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (c d : singularChainGroup R X n) :
    (barycentricSubdivisionLinearMap R X n).hom (c + d)
      = (barycentricSubdivisionLinearMap R X n).hom c
        + (barycentricSubdivisionLinearMap R X n).hom d := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold barycentricSubdivisionLinearMap; first | rfl | omega | ring | norm_num | simp_all | grind)
