-- Prove2me | solution 1 for Formalism.MainNotions.ArcLiftingSetup.lemma_M_prime_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:45:30.197798+00:00
-- url     : https://prove2.me/submissions/abd08868-a047-4197-8491-b263c3265f44

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
import Theorems.hex_eb.hex_58.Thm_Formalism_MainNotions_ArcLiftingSetup_killerVal_holds
import Theorems.hex_56.hex_aa.Thm_Formalism_MainNotions_ArcLiftingSetup_killerKills_holds
import Theorems.hex_20.hex_e7.Thm_Formalism_MainNotions_ArcLiftingSetup_killerKap_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.ArcLiftingSetup
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : Formalism.BasicNotions.HWOf D.loc) (F : Formalism.BasicNotions.FonOf D.loc D.locA HW) {C : ℝ} (hC : 8 ≤ C) (hLev : KillerLevL D.loc D.locA HW F)
    (hMod : KillerModL D.loc D.locA HW F) : adm8 D HW F C :=
  ⟨killerVal_holds, killerKills_holds, hLev, hMod, killerKap_of_le hC⟩
end Formalism.MainNotions.ArcLiftingSetup
