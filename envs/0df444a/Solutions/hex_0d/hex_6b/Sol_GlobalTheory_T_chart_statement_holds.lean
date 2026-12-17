-- Prove2me | solution 1 for GlobalTheory.T.chart_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:40:19.66084+00:00
-- url     : https://prove2.me/submissions/aaead257-e2dd-4b03-8ca4-771028dffac5

import Mathlib
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHolds
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_a8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHoldsStatement
import Theorems.hex_23.hex_66.Thm_GlobalTheory_FlatModel_chartSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ChartSt := by
  first | exact @GlobalTheory.FlatModel.chartSt | exact GlobalTheory.FlatModel.chartSt | (intros; apply GlobalTheory.FlatModel.chartSt <;> assumption)
end _root_.GlobalTheory.T
