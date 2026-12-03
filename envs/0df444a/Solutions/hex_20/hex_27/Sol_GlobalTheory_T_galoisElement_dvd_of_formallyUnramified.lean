-- Prove2me | solution 1 for GlobalTheory.T.galoisElement_dvd_of_formallyUnramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:04:36.063408+00:00
-- url     : https://prove2.me/submissions/d313ab97-0af7-478d-b639-684dd7438253

import Mathlib
import Definitions.hex_44.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisElementDvdOfFormallyUnramified
import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_ca.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMapGalElt
import Definitions.hex_41.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisElementDvdOfFormallyUnramifiedStatement
import Theorems.hex_20.hex_41.Thm_GlobalTheory_GoodEtale_galElt_dvd_of_unramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R C O : Type) [CommRing R] [CommRing C] [Algebra R C] [CommRing O] [Algebra R O]
    [Algebra.FormallyUnramified O (O ⊗[R] C)] [Algebra.EssFiniteType O (O ⊗[R] C)]
    (G : Type) [Group G] [DecidableEq G] (act : G →* (C ≃ₐ[R] C)) (b : R) (n : ℕ) (x y : Fin n → C),
      (∀ g, ∑ i, x i * act g (y i) = if g = 1 then algebraMap R C b else 0) →
    ∀ σ : C →ₐ[R] O, Function.Injective (GlobalTheory.GoodEtale.galMap act σ) →
    ∀ h : G, ∃ m' : O ⊗[R] C, GlobalTheory.GoodEtale.galElt act σ x y h = algebraMap R O b • m' := by
  first | (exact @GlobalTheory.GoodEtale.galElt_dvd_of_unramified) | (exact GlobalTheory.GoodEtale.galElt_dvd_of_unramified) | (intros; apply GlobalTheory.GoodEtale.galElt_dvd_of_unramified  <;> assumption)
end _root_.GlobalTheory.T
