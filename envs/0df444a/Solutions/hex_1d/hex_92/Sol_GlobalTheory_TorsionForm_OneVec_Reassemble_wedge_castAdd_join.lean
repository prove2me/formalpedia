-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.Reassemble.wedge_castAdd_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:33:05.907136+00:00
-- url     : https://prove2.me/submissions/072ef904-f59c-474f-a6b1-3472defa4b97

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity
import Theorems.hex_94.hex_63.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_mem_join_castAdd
import Theorems.hex_fc.hex_76.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_erase_join_castAdd
import Theorems.hex_26.hex_db.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_sgn_join_castAdd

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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.Reassemble
namespace GlobalTheory.TorsionForm.OneVec.Reassemble
theorem _root_.solution {m g : ℕ} (i : Fin m) (x : Ext (m + g)) (S : Finset (Fin m))
    (Z : Finset (Fin g)) :
    wedge (Fin.castAdd g i) x (join S Z) = if i ∈ S then sgn i S * x (join (S.erase i) Z) else 0 := by
  simp only [wedge, mem_join_castAdd, sgn_join_castAdd, erase_join_castAdd]
end GlobalTheory.TorsionForm.OneVec.Reassemble
