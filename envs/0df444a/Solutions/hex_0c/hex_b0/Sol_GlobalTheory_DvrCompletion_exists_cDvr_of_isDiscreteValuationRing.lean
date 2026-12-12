-- Prove2me | solution 1 for GlobalTheory.DvrCompletion.exists_cDvr_of_isDiscreteValuationRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:24:41.442438+00:00
-- url     : https://prove2.me/submissions/1d4bda77-35a8-4bfa-ad99-06d3084dcf6c

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteTraitOverClosedPointModification
import Definitions.hex_8f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCDvrOfIsDiscreteValuationRing
import Theorems.hex_34.hex_4a.Thm_GlobalTheory_Mum_exists_cDvr_injective_isLocalHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DvrCompletion
namespace GlobalTheory.DvrCompletion
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A], ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsLocalRing V), GlobalTheory.LN.CDvr V ∧ ∃ ι : A →+* V, Function.Injective ι ∧ IsLocalHom ι := by
  intro A _ _ _ _
  obtain ⟨V, _, _, _, ι, h, h1, h2⟩ := GlobalTheory.Mum.exists_cDvr_injective_isLocalHom A
  exact ⟨V, inferInstance, inferInstance, inferInstance, h, ι, h1, h2⟩
end GlobalTheory.DvrCompletion
