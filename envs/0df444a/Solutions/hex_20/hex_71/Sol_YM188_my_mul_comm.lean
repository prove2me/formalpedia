-- Prove2me | solution 1 for YM188.my_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:41:22.220909+00:00
-- url     : https://prove2.me/submissions/8e748a13-9b04-4c22-a711-71ab61d99a45

import Theorems.hex_fe.hex_b1.Thm_YM188_my_succ_mul
import Theorems.hex_e3.hex_69.Thm_YM188_my_zero_mul

open YM188

theorem solution (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => Eq.symm (my_zero_mul a)
  | Nat.succ n => Eq.trans (congrArg (fun x => x + a) (solution a n)) (Eq.symm (my_succ_mul n a))
