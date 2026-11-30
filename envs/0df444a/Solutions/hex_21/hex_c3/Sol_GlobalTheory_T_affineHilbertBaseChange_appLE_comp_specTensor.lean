-- Prove2me | solution 1 for GlobalTheory.T.affineHilbertBaseChange_appLE_comp_specTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:20:09.688399+00:00
-- url     : https://prove2.me/submissions/bc306be7-8a35-40cc-b9d1-d5a9ac6fc51e

import Mathlib
import Definitions.hex_0e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertBaseChangeAppLECompSpecTensor
import Mathlib
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_ef.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertBaseChangeAppLECompSpecTensorStatement
import Theorems.hex_f3.hex_13.Thm_GlobalTheory_HilbAff_bc_appLE_comp_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B C : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] (Z : Scheme.{0}) (h : Z ⟶ Spec (CommRingCat.of C)) (U : Z.Opens), letI := (GlobalTheory.HilbAff.secAlg A (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U).toAlgebra; ∀ φ : C →ₐ[A] Γ(Z, U), φ.toRingHom = GlobalTheory.HilbAff.secAlg C h U → ((GlobalTheory.HilbAff.bc A B (Spec.map (CommRingCat.ofHom (algebraMap A C))) h).appLE ⊤ ((pullback.snd (GlobalTheory.HilbAff.str A B) (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)))) ⁻¹ᵁ U) (by simp)).hom.comp (GlobalTheory.HilbAff.psi A B C) = (GlobalTheory.HilbAff.theta A B (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U).comp (Algebra.TensorProduct.map φ (AlgHom.id A B)).toRingHom := by
  first | (exact @GlobalTheory.HilbAff.bc_appLE_comp_psi) | (exact GlobalTheory.HilbAff.bc_appLE_comp_psi) | (intros; apply GlobalTheory.HilbAff.bc_appLE_comp_psi <;> assumption)
end _root_.GlobalTheory.T
