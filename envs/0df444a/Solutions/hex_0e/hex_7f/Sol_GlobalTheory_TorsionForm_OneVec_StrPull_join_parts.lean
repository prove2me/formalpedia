-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.StrPull.join_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:18:59.433963+00:00
-- url     : https://prove2.me/submissions/3d15b283-5714-4b37-a568-6c1ac34f7ae7

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Theorems.hex_91.hex_b3.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_mem_join_castAdd
import Theorems.hex_47.hex_0a.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_mem_join_natAdd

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
theorem _root_.solution {m g : ℕ} (U : Finset (Fin (m + g))) :
    join (basePart U) (fibrePart U) = U := by
  ext x
  refine Fin.addCases (fun i => ?_) (fun c => ?_) x
  · simp [basePart, mem_join_castAdd]
  · simp [fibrePart, mem_join_natAdd]
end GlobalTheory.TorsionForm.OneVec.StrPull
