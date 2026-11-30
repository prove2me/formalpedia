-- Prove2me | solution 1 for LateralTheory.DivDb.UnipotentPartTrivial.pow_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:15.556057+00:00
-- url     : https://prove2.me/submissions/b7c75b8b-26aa-4879-b67e-7a435ad47951

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_10.hex_56.Def_Development_EtaleCohomology_DivisorCycles_UnipotentPartTrivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnipotentPartTrivial
open LateralTheory.DivDb
namespace LateralTheory.DivDb.UnipotentPartTrivial
theorem _root_.solution {C : Type} [Field C] {N : ℕ} (E : Mat C N) (h : E * E = 0) (k : ℕ) (hk : 2 ≤ k) :
    E ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, sq, h, zero_mul]
end LateralTheory.DivDb.UnipotentPartTrivial
