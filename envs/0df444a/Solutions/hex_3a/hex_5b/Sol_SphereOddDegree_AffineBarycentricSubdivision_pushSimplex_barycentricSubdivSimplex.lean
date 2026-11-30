-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.pushSimplex_barycentricSubdivSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:34:40.299867+00:00
-- url     : https://prove2.me/submissions/6f0a2699-4652-456b-bba7-d33958003539

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Theorems.hex_74.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_pushSimplex_continuousMap
import Theorems.hex_35.hex_95.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivSimplex_continuousMap
import Theorems.hex_f1.hex_44.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularSimplices_ext


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : singularSimplices X n) :
    pushSimplex f n (barycentricSubdivSimplex X n π σ)
      = barycentricSubdivSimplex Y n π (pushSimplex f n σ) := by
  apply singularSimplices_ext
  rw [pushSimplex_continuousMap, barycentricSubdivSimplex_continuousMap,
    barycentricSubdivSimplex_continuousMap, pushSimplex_continuousMap]
  rfl
end SphereOddDegree.AffineBarycentricSubdivision
