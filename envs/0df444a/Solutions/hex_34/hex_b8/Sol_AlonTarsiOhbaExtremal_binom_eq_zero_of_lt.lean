-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.binom_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:50:12.079201+00:00
-- url     : https://prove2.me/submissions/cb86b0b2-2244-4469-903d-d247722b9234

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]
