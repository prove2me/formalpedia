-- Prove2me | solution 1 for GlobalTheory.crysOnCond_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:48:02.200151+00:00
-- url     : https://prove2.me/submissions/b701847f-bc0f-4ebb-a672-561d60db5f17

import Mathlib
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_ee.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOnOfIsCrys
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysOnCondOfEveryDatum
import Theorems.hex_8a.hex_aa.Thm_GlobalTheory_CrysOnLevel_isCrysOn_of_isCrys


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), CrysOnCond D HW F :=
  fun D HW _ l _ K s LL h Y hY => GlobalTheory.CrysOnLevel.isCrysOn_of_isCrys D HW l K s LL h Y hY
end GlobalTheory
