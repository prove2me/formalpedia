-- Prove2me | solution 2 for WalshScramble.binom_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:37:27.938192+00:00
-- url     : https://prove2.me/submissions/a3eec331-8862-4f91-81f5-87bdc4b75595

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [binom]
      rw [ih j (by omega), ih (j + 1) (by omega)]
