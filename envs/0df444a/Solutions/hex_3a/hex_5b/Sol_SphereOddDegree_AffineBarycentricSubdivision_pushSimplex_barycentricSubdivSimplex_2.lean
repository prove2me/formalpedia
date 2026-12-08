-- Prove2me | solution 2 for SphereOddDegree.AffineBarycentricSubdivision.pushSimplex_barycentricSubdivSimplex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:11:33.404817+00:00
-- url     : https://prove2.me/submissions/dae9e093-db7d-44cd-ae0a-b707fc212c4e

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
theorem solution {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : singularSimplices X n) :
    pushSimplex f n (barycentricSubdivSimplex X n π σ)
      = barycentricSubdivSimplex Y n π (pushSimplex f n σ) := by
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
  | (try unfold pushSimplex; try unfold barycentricSubdivSimplex; first | rfl | omega | ring | norm_num | simp_all | grind)
