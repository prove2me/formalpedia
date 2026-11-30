-- Prove2me | solution 1 for P2M_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_succ__3fdaa1fd944a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:51.774664+00:00
-- url     : https://prove2.me/submissions/e1913b9a-4b13-4484-ae94-5bc7597b93b1

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Mathlib
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Theorems.hex_6a.hex_59.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_succ
import Theorems.hex_93.hex_c7.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_zero


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Finset
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (X : TopCat.{0})
    (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterLinearMap R X (N + 1) n c
      = (barycentricSubdivisionLinearMap R X n).hom
          (barycentricSubdivisionIterLinearMap R X N n c) := by
  induction N generalizing c with
  | zero =>
    rw [barycentricSubdivisionIterLinearMap_succ, barycentricSubdivisionIterLinearMap_zero,
        barycentricSubdivisionIterLinearMap_zero]
  | succ N ih =>
    rw [barycentricSubdivisionIterLinearMap_succ, ih, ← barycentricSubdivisionIterLinearMap_succ]
end SphereOddDegree.AffineBarycentricSubdivision
