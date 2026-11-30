-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.phi_pullBaseL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:23:36.176385+00:00
-- url     : https://prove2.me/submissions/0f397871-f6e3-469f-b37b-ebe07e325c4e

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_66.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiPullBaseComm
import Theorems.hex_9b.hex_cd.Thm_GlobalTheory_TorsionForm_OneVec_card_pair_castAdd_natAdd
import Theorems.hex_2c.hex_b3.Thm_GlobalTheory_TorsionForm_OneVec_card_of_ne_small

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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
namespace GlobalTheory.TorsionForm.OneVec
theorem _root_.solution {n : ℕ} (a : Fin n → ℂ) (y : Ext (n + n)) :
    phi (pullBaseL a y) = pullBaseL a (phi y) := by
  funext S
  show phi (pullBase a y) S = pullBase a (phi y) S
  simp only [phi, pullBase]
  split_ifs with h0 h1 h2
  · subst h0; simp
  · subst h1; simp [Finset.mul_sum]
  · subst h2; simp [Finset.mul_sum]
  · rw [card_of_ne_small S h0 h1 h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [card_pair_castAdd_natAdd]
    ring
end GlobalTheory.TorsionForm.OneVec
