-- Prove2me | solution 1 for GlobalTheory.Fc.PeriodEntriesOverColumns.constructedPoint_referenceChainWord_formsMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:23:54.218517+00:00
-- url     : https://prove2.me/submissions/130b9e25-ea49-4f98-a7c1-f00572172b0f

import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_7e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapAtEveryTrueColumnMemberStatement
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PropertyAtConstructedPointsOfTrueColumnsViewStatement
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_07.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ReferenceChainEvaluationBundlePointsOverColumnsA
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_f5.hex_26.Thm_GlobalTheory_T_aux_of_ok_of_pins
import Theorems.hex_57.hex_b8.Thm_GlobalTheory_T_property_at_constructedPoints_of_trueColumnsView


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
noncomputable section
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.PeriodEntriesOverColumns
namespace GlobalTheory.Fc.PeriodEntriesOverColumns
theorem _root_.solution (Q : V4.Slot) (hQ : OverCols Q) (K : Ctx) (β : BPt K) (hq : β.Is Q) :
    ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 β.D u :=
  GlobalTheory.T.property_at_constructedPoints_of_trueColumnsView (fun D _ => ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u)
    (fun _ _ _ w Z _ _ _ _ _ => GlobalTheory.T.aux_of_ok_of_pins w.I w.ok w.pins w.l Z)
    K β (hQ _ _ _ _ _ hq)
end GlobalTheory.Fc.PeriodEntriesOverColumns
