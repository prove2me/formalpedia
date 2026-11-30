-- Prove2me | solution 1 for GlobalTheory.exists_maximalIdeal_adicCompletion_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:08.875952+00:00
-- url     : https://prove2.me/submissions/7002856d-bd3d-4ce4-b2fa-c018bd72c79a

import Mathlib
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_26.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdicCompletionLift
import Theorems.hex_3d.hex_14.Thm_GlobalTheory_exists_adicCompletion_ringHom_extend


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] (φ : A →+* R),
      IsAdicComplete (maximalIdeal R) R → (maximalIdeal A).map φ = maximalIdeal R →
      ∃ ψ : AdicCompletion (maximalIdeal A) A →+* R,
        ψ.comp (algebraMap A (AdicCompletion (maximalIdeal A) A)) = φ := by
  intro A R _ _ _ _ φ hc hm
  haveI : IsAdicComplete ((maximalIdeal A).map φ) R := hm ▸ hc
  exact exists_adicCompletion_ringHom_extend (maximalIdeal A) φ
end GlobalTheory
