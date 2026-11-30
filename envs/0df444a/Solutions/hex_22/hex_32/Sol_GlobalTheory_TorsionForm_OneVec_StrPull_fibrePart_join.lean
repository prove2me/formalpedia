-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.StrPull.fibrePart_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:19:08.89061+00:00
-- url     : https://prove2.me/submissions/8be7de33-d937-4095-99a3-6494d204170e

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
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
theorem _root_.solution {m g : ℕ} (S : Finset (Fin m)) (I : Finset (Fin g)) :
    fibrePart (join S I) = I := by
  ext i; simp [fibrePart, mem_join_natAdd]
end GlobalTheory.TorsionForm.OneVec.StrPull
