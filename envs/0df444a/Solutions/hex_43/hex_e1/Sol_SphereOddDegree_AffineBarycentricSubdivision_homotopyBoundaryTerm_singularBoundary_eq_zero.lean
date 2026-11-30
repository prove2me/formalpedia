-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.homotopyBoundaryTerm_singularBoundary_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:35:51.674766+00:00
-- url     : https://prove2.me/submissions/199b9ddd-2db8-45a2-8451-82aa20be7bff

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Theorems.hex_65.hex_62.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularBoundary_boundary_zero
import Theorems.hex_cc.hex_eb.Thm_SphereOddDegree_AffineBarycentricSubdivision_homotopyBoundaryTerm_succ

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R] (X : TopCat.{0})
    (n : ℕ) (c : singularChainGroup R X (n+1)) :
    homotopyBoundaryTerm R X n ((singularBoundary R X n).hom c) = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [homotopyBoundaryTerm_succ, singularBoundary_boundary_zero, map_zero]
end SphereOddDegree.AffineBarycentricSubdivision
