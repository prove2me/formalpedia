-- Prove2me | solution 1 for GlobalTheory.T.rowTest_realPlaces_definitePeriods_onOneLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:07:14.260307+00:00
-- url     : https://prove2.me/submissions/b356af2d-85fd-41c4-979a-60c2c16590dc

import Mathlib
import Definitions.hex_08.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestRealPlacesDefinitePeriodsOnOneLine
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestRealPlacesDefinitePeriodsOnOneLineStatement
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_39.hex_79.Thm_GlobalTheory_RowReal_periodsOnLine_big


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RowClaim GlobalTheory.RowReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Big fun ch => PeriodsOnLine ch := by
  first | exact @GlobalTheory.RowReal.periodsOnLine_big | exact GlobalTheory.RowReal.periodsOnLine_big | (intros; apply GlobalTheory.RowReal.periodsOnLine_big <;> assumption)
end _root_.GlobalTheory.T
