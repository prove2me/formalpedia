-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:30.143893+00:00
-- url     : https://prove2.me/submissions/c13a11d9-91ca-4577-a089-45420db6b71e

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Mathlib
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
theorem solution (n : ℕ) (v : Delta n) :
    singularSimplexAsContinuousMap (TopCat.of (Delta n)) 0 (constSimplex0 n v)
      = ContinuousMap.const (Delta 0) v := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold singularSimplexAsContinuousMap; try unfold TopCat.of; try unfold Delta; first | fun_prop | continuity | measurability | simp_all | aesop)
