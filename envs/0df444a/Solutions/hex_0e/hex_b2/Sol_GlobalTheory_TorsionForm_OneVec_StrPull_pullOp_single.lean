-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.StrPull.pullOp_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:48:48.019131+00:00
-- url     : https://prove2.me/submissions/b67d068f-98e0-4108-8da0-5a17998c020d

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_rhoL_single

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
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.StrPull
namespace GlobalTheory.TorsionForm.OneVec.StrPull
theorem _root_.solution {n g : ℕ} (a : Fin n → ℂ) (K : Ext (n + n + g) →L[ℂ] Ext (n + n + g))
    (I : Finset (Fin g)) :
    pullOp a K (Pi.single (join ∅ I) 1) = pullFull a (K (Pi.single (join ∅ I) 1)) := by
  rw [pullOp, ContinuousLinearMap.sum_apply, Finset.sum_eq_single (∅ : Finset (Fin (1 + 1)))]
  · simp only [ContinuousLinearMap.comp_apply, rhoL_single, if_true]
    simp [lamL]
    rfl
  · intro S _ hS
    simp [ContinuousLinearMap.comp_apply, rhoL_single, hS]
  · intro h; exact absurd (Finset.mem_univ _) h
end GlobalTheory.TorsionForm.OneVec.StrPull
