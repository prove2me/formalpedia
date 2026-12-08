-- Prove2me | solution 3 for FunctorialResolution.EmbeddedResolution.graphJacobianMinorMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:31.58148+00:00
-- url     : https://prove2.me/submissions/904d428c-37a3-434e-8142-c58448ff9e41

import Mathlib
import Definitions.hex_41.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_GraphAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {R : Type u} [CommRing R] {σ τ : Type u}
noncomputable section
theorem solution (f : τ → MvPolynomial σ R) (v : τ → σ) (i j : τ) :
    graphJacobianMinorMatrix f v i j = MvPolynomial.pderiv (v i) (f j) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold graphJacobianMinorMatrix; try unfold MvPolynomial.pderiv; first | rfl | simp_all | ring | omega | grind | aesop)
