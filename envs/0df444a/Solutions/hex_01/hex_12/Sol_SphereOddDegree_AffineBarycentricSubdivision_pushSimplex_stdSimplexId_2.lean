-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.pushSimplex_stdSimplexId
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:28.885536+00:00
-- url     : https://prove2.me/submissions/6fd9c302-9031-4cb2-b594-bb1562a16222

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
theorem solution (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    pushSimplex (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) n
        (stdSimplexIdSingularSimplex n) = σ := by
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
  | (try unfold pushSimplex; try unfold TopCat.ofHom; try unfold singularSimplexAsContinuousMap; first | rfl | omega | ring | norm_num | simp_all | grind)
