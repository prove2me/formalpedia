-- Prove2me | solution 1 for WalshScramble.binom_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:34:13.881222+00:00
-- url     : https://prove2.me/submissions/cdbea69c-229e-470d-a4ff-6d725f78bbfe

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩; simp [binom]
  | succ m ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    simp [binom, ih j (by omega), ih (j+1) (by omega)]
