-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyBoundaryTerm_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:46:41.422656+00:00
-- url     : https://prove2.me/submissions/c33b2153-7a29-44e9-a7ce-ae005587ed82

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false
theorem solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (N m : ℕ) (c : singularChainGroup R X (m+1)) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X N (m+1) c
      = barycentricSubdivisionIterHomotopyLinearMap R X N m
          ((singularBoundary R X m).hom c) := by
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
  | (try unfold barycentricSubdivisionIterHomotopyBoundaryTerm; try unfold barycentricSubdivisionIterHomotopyLinearMap; try unfold singularBoundary; first | rfl | omega | ring | norm_num | simp_all | grind)
