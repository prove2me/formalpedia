-- Prove2me | solution 1 for GlobalTheory.SpecWidePullback.specHomEquiv_symm_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:16.209568+00:00
-- url     : https://prove2.me/submissions/71c43635-d21a-4844-80b4-189552ce16e7

import Mathlib
import Definitions.hex_5f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYoneda
import Theorems.hex_c8.hex_21.Thm_GlobalTheory_SpecWidePullback_specHomEquiv_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.SpecWidePullback
namespace GlobalTheory.SpecWidePullback
theorem _root_.solution (X : Scheme.{0}) {R R' : CommRingCat.{0}} (y : X ⟶ Spec R) (ψ : R' ⟶ R) :
    (specHomEquiv X R').symm (y ≫ Spec.map ψ) = ψ ≫ (specHomEquiv X R).symm y := by
  rw [Equiv.symm_apply_eq, specHomEquiv_comp, Equiv.apply_symm_apply]
end GlobalTheory.SpecWidePullback
