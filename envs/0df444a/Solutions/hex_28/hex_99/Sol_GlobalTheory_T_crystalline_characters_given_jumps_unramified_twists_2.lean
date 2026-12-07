-- Prove2me | solution 2 for GlobalTheory.T.crystalline_characters_given_jumps_unramified_twists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:50.30629+00:00
-- url     : https://prove2.me/submissions/7192f3be-85d8-46ac-af7a-de665dd0dd84

import Mathlib
import Definitions.hex_24.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwists
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_7d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwistsStatement
import Theorems.hex_b8.hex_1d.Thm_GlobalTheory_CrysCharJumps_adm20_of_fonOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Formalism.MainNotions.tableLineDegreeTwo.adm20 D HW F := by
  first | exact @GlobalTheory.CrysCharJumps.adm20_of_fonOf | exact GlobalTheory.CrysCharJumps.adm20_of_fonOf | (intros; apply GlobalTheory.CrysCharJumps.adm20_of_fonOf <;> assumption)
end _root_.GlobalTheory.T
