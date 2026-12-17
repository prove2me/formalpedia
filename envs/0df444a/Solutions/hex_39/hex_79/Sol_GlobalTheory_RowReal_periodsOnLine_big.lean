-- Prove2me | solution 1 for GlobalTheory.RowReal.periodsOnLine_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:48:41.717428+00:00
-- url     : https://prove2.me/submissions/4d303b1e-7a0a-47f0-aca5-575cde7ae56f

import Mathlib
import Definitions.hex_28.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodsOnLineOfInvLine
import Definitions.hex_77.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankInvFunBranch
import Definitions.hex_9e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodsInvariantFunctionalStatement
import Definitions.hex_08.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestRealPlacesDefinitePeriodsOnOneLine
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_d5.hex_4a.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_big_mono
import Theorems.hex_4f.hex_b3.Thm_Formalism_MainNotions_RadialRules_big_mono
import Theorems.hex_3a.hex_c5.Thm_GlobalTheory_OneFunctional_oneLine
import Theorems.hex_5e.hex_13.Thm_GlobalTheory_RowReal_big_mono
import Theorems.hex_bd.hex_ba.Thm_GlobalTheory_RowReal_periodsOnLine_of_invLine
import Theorems.hex_d7.hex_ab.Thm_GlobalTheory_T_rowTest_definitePeriods_invariant_functional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RowClaim GlobalTheory.RowReal
namespace GlobalTheory.RowReal
theorem _root_.solution : Big fun ch => PeriodsOnLine ch :=
  big_mono (fun ch h => periodsOnLine_of_invLine GlobalTheory.OneFunctional.oneLine ch h) GlobalTheory.T.rowTest_definitePeriods_invariant_functional
end GlobalTheory.RowReal
