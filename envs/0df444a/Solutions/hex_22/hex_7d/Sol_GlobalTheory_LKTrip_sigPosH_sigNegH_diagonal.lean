-- Prove2me | solution 1 for GlobalTheory.LKTrip.sigPosH_sigNegH_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:14:52.939202+00:00
-- url     : https://prove2.me/submissions/1cc19f15-00e2-4884-9c84-c78879c82898

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_6b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSubtypeEqOfMultiset
import Theorems.hex_ae.hex_d0.Thm_GlobalTheory_SigDiag_eigenvalues_multiset_eq
import Theorems.hex_cc.hex_b0.Thm_GlobalTheory_SigDiag_card_subtype_eq_of_multiset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKTrip Finset
open GlobalTheory GlobalTheory.LKTrip
namespace GlobalTheory.LKTrip
theorem _root_.solution : ∀ (n : ℕ) (r : Fin n → ℝ)
    (hA : (Matrix.diagonal (fun i => ((r i : ℝ) : ℂ))).IsHermitian),
    sigPosH hA = Fintype.card {i // 0 < r i} ∧ sigNegH hA = Fintype.card {i // r i < 0} := by
  intro n r hA
  have h := GlobalTheory.SigDiag.eigenvalues_multiset_eq r hA
  exact ⟨GlobalTheory.SigDiag.card_subtype_eq_of_multiset h (fun x => 0 < x),
    GlobalTheory.SigDiag.card_subtype_eq_of_multiset h (fun x => x < 0)⟩
end GlobalTheory.LKTrip
