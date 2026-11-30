-- Prove2me | solution 1 for GlobalTheory.NB.LT.EEBasic.algebraMap_EE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:45.446643+00:00
-- url     : https://prove2.me/submissions/a50a62fe-b7f1-4867-b858-052a9f9b7c3d

import Mathlib
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfDvdXPowMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB.LT
open GlobalTheory GlobalTheory.NB GlobalTheory.NB.LT GlobalTheory.NB.LT.EEBasic
variable {O : Type} [CommRing O]
namespace GlobalTheory.NB.LT.EEBasic
theorem _root_.solution (l : ℕ) (a : O⟦X⟧) : algebraMap O⟦X⟧ (EE O l) a =
    algebraMap (Localization.Away (X : O⟦X⟧)) (EE O l)
      (algebraMap O⟦X⟧ (Localization.Away (X : O⟦X⟧)) a) := by
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply]; rfl
end GlobalTheory.NB.LT.EEBasic
