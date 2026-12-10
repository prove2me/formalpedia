-- Prove2me | solution 2 for YM192Core.succ_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:40:33.556294+00:00
-- url     : https://prove2.me/submissions/9073f50e-812f-4f46-a1d3-eff22267c692

import Theorems.hex_94.hex_ae.Thm_YM192Core_add_assoc_c
import Theorems.hex_a5.hex_49.Thm_YM192Core_add_comm_c

open YM192Core

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 =>
    calc (a + 1) * (b + 1)
      _ = (a + 1) * b + (a + 1) := rfl
      _ = (a * b + b) + (a + 1) := congrArg (· + (a + 1)) (solution a b)
      _ = ((a * b + b) + a) + 1 := (add_assoc_c (a * b + b) a 1).symm
      _ = (a * b + (b + a)) + 1 := congrArg (· + 1) (add_assoc_c (a * b) b a)
      _ = (a * b + (a + b)) + 1 := congrArg (fun x => (a * b + x) + 1) (add_comm_c b a)
      _ = ((a * b + a) + b) + 1 := congrArg (· + 1) (add_assoc_c (a * b) a b).symm
      _ = (a * b + a) + (b + 1) := add_assoc_c (a * b + a) b 1
