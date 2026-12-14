-- Prove2me | solution 3 for SphereOddDegree.cochainEval_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:27:40.577613+00:00
-- url     : https://prove2.me/submissions/12c8aa89-6246-4fab-b007-5cfaa0ca7774

import Mathlib
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
theorem solution {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (φ ψ : singularCochainGroup R Z p) (τ : singularSimplices Z p) :
    cochainEval p (φ + ψ) τ = cochainEval p φ τ + cochainEval p ψ τ := by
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
  | (try unfold cochainEval; first | rfl | omega | ring | norm_num | simp_all | grind)
