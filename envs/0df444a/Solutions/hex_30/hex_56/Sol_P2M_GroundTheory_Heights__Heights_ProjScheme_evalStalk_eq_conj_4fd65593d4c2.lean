-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_eq_conj_4fd65593d4c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:39:15.296125+00:00
-- url     : https://prove2.me/submissions/4b921803-ecf8-41ba-99e2-782a9c2a073c

import Mathlib
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Definitions.hex_77.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_FinrankFibreAtOfIsInvertibleSheaf
import Definitions.hex_f6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexFibre
import Theorems.hex_ab.hex_45.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_conj_6ab484429832
import Theorems.hex_85.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_smul_8b3f39e06d12


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ} (X : ProjScheme A N) {ρ : A →+* ℂ}
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution {p : X.X} {w w' : Fin (N + 1) → ℂ} (c : ℂˣ)
    (hw : w' = (c : ℂ) • CP.conjVec w) (h : IsOver ρ w (X.ι.base p))
    (h' : IsOver ((starRingEnd ℂ).comp ρ) w' (X.ι.base p)) :
    X.evalStalk h' = (starRingEnd ℂ).comp (X.evalStalk h) := by
  subst hw
  have : X.evalStalk h' = X.evalStalk (h.conj.smul c.ne_zero) := rfl
  rw [this, X.evalStalk_smul h.conj c.ne_zero, X.evalStalk_conj h]
end GroundTheory.Heights₂.Heights.ProjScheme
