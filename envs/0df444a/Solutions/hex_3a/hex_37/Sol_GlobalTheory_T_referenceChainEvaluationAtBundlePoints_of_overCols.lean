-- Prove2me | solution 1 for GlobalTheory.T.referenceChainEvaluationAtBundlePoints_of_overCols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T07:32:16.165509+00:00
-- url     : https://prove2.me/submissions/3d48d58e-8ba3-486b-a54c-529e7bf86890

import Mathlib
import Definitions.hex_07.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferenceChainEvaluationBundlePointsOverColumnsA
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferenceChainEvaluationBundlePointsOverColumnsAStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_50.hex_63.Thm_GlobalTheory_Fc_PeriodEntriesOverColumns_referenceChainEvaluation_bundlePoints_overColumns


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
theorem _root_.solution : ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), PeriodEntriesOverColumns.ReferenceChainEvaluationAtBundlePoints Q Lk := by
  first | exact @GlobalTheory.Fc.PeriodEntriesOverColumns.referenceChainEvaluation_bundlePoints_overColumns | exact GlobalTheory.Fc.PeriodEntriesOverColumns.referenceChainEvaluation_bundlePoints_overColumns | (intros; apply GlobalTheory.Fc.PeriodEntriesOverColumns.referenceChainEvaluation_bundlePoints_overColumns <;> assumption)
end _root_.GlobalTheory.T
