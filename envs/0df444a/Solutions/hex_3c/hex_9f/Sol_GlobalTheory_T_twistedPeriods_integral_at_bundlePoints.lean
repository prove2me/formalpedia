-- Prove2me | solution 1 for GlobalTheory.T.twistedPeriods_integral_at_bundlePoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:49:24.402523+00:00
-- url     : https://prove2.me/submissions/e87aac05-79fa-4e51-b38b-291f2ecc55cb

import Mathlib
import Definitions.hex_48.hex_16.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodsIntegralAtBundlePoints
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_3b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodsIntegralAtBundlePointsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e6.hex_fc.Thm_GlobalTheory_Fc_PeriodEntriesOverColumns_row_aPerTw_of_overCols


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), PeriodEntriesOverColumns.TwistedPeriodAtBundlePoints Q Lk := by
  first | exact @GlobalTheory.Fc.PeriodEntriesOverColumns.row_aPerTw_of_overCols | exact GlobalTheory.Fc.PeriodEntriesOverColumns.row_aPerTw_of_overCols | (intros; apply GlobalTheory.Fc.PeriodEntriesOverColumns.row_aPerTw_of_overCols <;> assumption)
end _root_.GlobalTheory.T
