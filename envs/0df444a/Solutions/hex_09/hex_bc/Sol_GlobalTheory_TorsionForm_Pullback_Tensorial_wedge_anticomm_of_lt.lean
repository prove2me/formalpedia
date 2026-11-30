-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:59.248345+00:00
-- url     : https://prove2.me/submissions/2b8c4e1d-39e6-4622-a5dd-f4b2e9d8695a

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Theorems.hex_63.hex_9e.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_sgn_erase_of_lt
import Theorems.hex_db.hex_97.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_sgn_erase_of_gt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial
namespace GlobalTheory.TorsionForm.Pullback.Tensorial
theorem _root_.solution {m : ℕ} {i j : Fin m} (h : i < j) (w : Ext m) :
    wedge i (wedge j w) = -wedge j (wedge i w) := by
  funext S
  simp only [wedge, Pi.neg_apply, Finset.mem_erase]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp only [hi, hj, ne_eq, h.ne, h.ne', not_false_eq_true, and_self, if_true,
      sgn_erase_of_lt hi h, sgn_erase_of_gt S h, Finset.erase_right_comm (s := S) (a := i) (b := j)]
    ring
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
end GlobalTheory.TorsionForm.Pullback.Tensorial
