-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.card_selfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:54:54.249866+00:00
-- url     : https://prove2.me/submissions/911012b9-8d9a-48b1-89f9-c6ef5d5ab91f

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_12.hex_5b.Thm_GlobalTheory_FiniteOrders_card_eq_card_selfAdjoint_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution {q : ℕ} (hq : Nat.card K = q ^ 2) (hs : ∃ a : K, star a ≠ a) :
    Nat.card (selfAdjoint K) = q := by
  rw [card_eq_card_selfAdjoint_sq hs] at hq
  exact (Nat.pow_left_injective two_ne_zero hq)
end GlobalTheory.FiniteOrders
