-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:51:58.429608+00:00
-- url     : https://prove2.me/submissions/5de17f3e-96a9-456e-b85e-432b36ddb1e2

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (x : Int) (hx : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := by
  induction k with
  | zero =>
    rw [Int.pow_zero]
    decide
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hx
