-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyBoundaryTerm_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:07:15.880794+00:00
-- url     : https://prove2.me/submissions/91a0c88d-30f1-4907-a7df-00277c97bc3b

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (N m : ℕ) (c : singularChainGroup R X (m+1)) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X N (m+1) c
      = barycentricSubdivisionIterHomotopyLinearMap R X N m
          ((singularBoundary R X m).hom c) := rfl
end SphereOddDegree.AffineBarycentricSubdivision
