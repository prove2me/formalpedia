-- Prove2me | solution 1 for SphereOddDegree.iterHomotopyBoundaryTerm_eq_zero_of_full_cycle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:57.342373+00:00
-- url     : https://prove2.me/submissions/abdff784-bd03-4293-9c8c-a99462c0e406

import Mathlib
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_74.hex_1d.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionHomotopySmall
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
import Definitions.hex_0c.hex_34.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologyInjectivity
import Theorems.hex_2b.hex_73.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyBoundaryTerm_succ


set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ)
    (z : singularChainGroup R X n)
    (hz : ((singularChainComplex R X).d n ((ComplexShape.down ℕ).next n)).hom z = 0) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X N n z = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [barycentricSubdivisionIterHomotopyBoundaryTerm_succ]
    rw [ComplexShape.next_eq' (ComplexShape.down ℕ) (j := n) rfl] at hz
    have hz' : (singularBoundary R X n).hom z = 0 := hz
    rw [hz', map_zero]
end SphereOddDegree
