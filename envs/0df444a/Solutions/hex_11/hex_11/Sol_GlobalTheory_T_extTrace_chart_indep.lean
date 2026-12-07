-- Prove2me | solution 1 for GlobalTheory.T.extTrace_chart_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:30:20.949163+00:00
-- url     : https://prove2.me/submissions/eacd4358-f961-4e79-a82e-258edcf5a1fb

import Mathlib
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceChartIndep
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceChartIndepStatement
import Theorems.hex_73.hex_ee.Thm_GlobalTheory_SecForm_extTrace_midIn_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n} (T : HermSeq A 1 1) (a b : T.κ) (i : A.ι) {v : V n}, v ∈ chartSet T a i ∩ chartSet T b i → extTrace (midIn T a i) v = extTrace (midIn T b i) v := by
  first | exact @GlobalTheory.SecForm.extTrace_midIn_indep | exact GlobalTheory.SecForm.extTrace_midIn_indep | (intros; apply GlobalTheory.SecForm.extTrace_midIn_indep <;> assumption)
end _root_.GlobalTheory.T
