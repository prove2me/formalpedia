-- Prove2me | solution 1 for YM191Core.mul_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:31:38.182396+00:00
-- url     : https://prove2.me/submissions/f847538b-3422-43fc-b15e-aaca5f00d0c3

import Theorems.hex_60.hex_a0.Thm_YM191Core_succ_mul_c
import Theorems.hex_9b.hex_fe.Thm_YM191Core_zero_mul_c

open YM191Core

theorem solution (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (zero_mul_c a).symm
  | b + 1 => Eq.trans (congrArg (· + a) (solution a b)) (succ_mul_c b a).symm
