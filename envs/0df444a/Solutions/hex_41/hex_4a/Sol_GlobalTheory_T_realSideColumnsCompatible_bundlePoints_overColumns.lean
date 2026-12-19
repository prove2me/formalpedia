-- Prove2me | solution 1 for GlobalTheory.T.realSideColumnsCompatible_bundlePoints_overColumns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:27:25.322689+00:00
-- url     : https://prove2.me/submissions/609612af-f027-48e3-841e-84204461736d

import Mathlib
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RealSideColumnsCompatibleBundlePointsOverColumns
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_86.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RealSideColumnsCompatibleBundlePointsOverColumnsStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f3.hex_da.Thm_GlobalTheory_Fc_PeriodEntriesOverColumns_row_tie_of_overCols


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
theorem _root_.solution : ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), PeriodEntriesOverColumns.Row_tie Q Lk := by
  first | exact @GlobalTheory.Fc.PeriodEntriesOverColumns.row_tie_of_overCols | exact GlobalTheory.Fc.PeriodEntriesOverColumns.row_tie_of_overCols | (intros; apply GlobalTheory.Fc.PeriodEntriesOverColumns.row_tie_of_overCols <;> assumption)
end _root_.GlobalTheory.T
