-- Prove2me | solution 1 for GlobalTheory.T.str_pull_operator_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:13:28.324433+00:00
-- url     : https://prove2.me/submissions/bf555694-f6a2-42c4-9af1-18f3269afb21

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEqStatement
import Theorems.hex_d2.hex_6c.Thm_GlobalTheory_TorsionForm_OneVec_strN_pullOp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n g : ℕ} (a : Fin n → ℂ) (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g)), strN (pullOp a K) = pullBaseL a (strN K) := by
  first | exact @GlobalTheory.TorsionForm.OneVec.strN_pullOp | exact GlobalTheory.TorsionForm.OneVec.strN_pullOp | (intros; apply GlobalTheory.TorsionForm.OneVec.strN_pullOp <;> assumption)
end _root_.GlobalTheory.T
