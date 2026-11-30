-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.StrPull.join_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:28:35.57292+00:00
-- url     : https://prove2.me/submissions/3ebad077-b459-41ec-a101-bd0d8192dad1

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Theorems.hex_86.hex_c0.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_basePart_join
import Theorems.hex_22.hex_32.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_fibrePart_join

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
theorem _root_.solution {m g : ℕ} {S S' : Finset (Fin m)} {I I' : Finset (Fin g)}
    (h : join S I = join S' I') : S = S' ∧ I = I' := by
  refine ⟨?_, ?_⟩
  · rw [← basePart_join S I, h, basePart_join]
  · rw [← fibrePart_join S I, h, fibrePart_join]
end GlobalTheory.TorsionForm.OneVec.StrPull
