-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.Reassemble.pull_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:58.115504+00:00
-- url     : https://prove2.me/submissions/a7eeca76-793e-4803-b0e0-e46279a73018

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity
import Theorems.hex_ac.hex_c2.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_basePart_join
import Theorems.hex_cb.hex_1d.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_fibrePart_join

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
theorem _root_.solution {n g : ℕ} (a : Fin n → ℂ) (w : Ext (1 + 1 + g)) (S : Finset (Fin (1 + 1))) :
    pullFullL a (rhoL (n := n) S w) = fun U => if basePart U = ∅ then w (join S (fibrePart U)) else 0 := by
  funext U
  show pullFull a (rhoL (n := n) S w) U = _
  have hy : (fun S' : Finset (Fin (n + n)) => rhoL (n := n) S w (join S' (fibrePart U))) =
      fun S' => if S' = ∅ then w (join S (fibrePart U)) else 0 := by
    funext S'
    show (if basePart (join S' (fibrePart U)) = ∅ then w (join S (fibrePart (join S' (fibrePart U)))) else 0) = _
    rw [basePart_join, fibrePart_join]
  unfold pullFull
  rw [hy]
  unfold pullBase
  split_ifs <;> simp_all
end GlobalTheory.TorsionForm.OneVec.Reassemble
