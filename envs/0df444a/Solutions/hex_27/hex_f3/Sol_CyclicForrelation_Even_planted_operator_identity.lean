-- Prove2me | solution 1 for CyclicForrelation.Even.planted_operator_identity
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-11-27T21:41:25.557207+00:00
-- url     : https://prove2.me/submissions/5f47ff8c-2b04-4c7c-ae0f-2212c8fd8ecc

import Theorems.hex_12.hex_6e.Thm_CyclicForrelation_Even_interleaved_character_operator
import Theorems.hex_e7.hex_69.Thm_CyclicForrelation_Even_planted_inner_product
import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

open CyclicForrelation.Even

theorem solution (n m : ℕ) (hm : 2 ≤ m) (t : Fin (m - 1) → Cube n)
    (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool) :
    cyclicOperator (plantedTuple t A B) = hadamard n * phaseOracle B * hadamard n := by
  -- Even positions of Construction 2 are the characters of T_i + T_{i+1}.
  have ha : ∀ i : Fin m, plantedTuple t A B ⟨2 * i.val, by have := i.isLt; omega⟩ =
      characterBit (extendedShift t i.val + extendedShift t (i.val + 1)) := by
    intro i
    funext x
    have h2 : (2 * i.val) % 2 = 0 := by omega
    have h3 : (2 * i.val) / 2 = i.val := by omega
    simp [plantedTuple, h2, h3]
  -- W = H (∏_i P_{T_i + T_{i+1}} D_{f_{2i+1}}) H, and the inner product telescopes to D_B.
  have h1 := interleaved_character_operator n m (plantedTuple t A B)
    (fun i => extendedShift t i.val + extendedShift t (i.val + 1)) ha
  have h2 := planted_inner_product n m hm t A B
  exact h1.trans (congrArg (fun M => hadamard n * M * hadamard n) h2)
