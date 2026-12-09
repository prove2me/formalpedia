-- Prove2me | solution 1 for YM193Core.succ_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:50:10.133093+00:00
-- url     : https://prove2.me/submissions/495dff5d-0998-4b6d-a48a-42ba19fd0db8

import Theorems.hex_1e.hex_9a.Thm_YM193Core_add_assoc_c
import Theorems.hex_7a.hex_68.Thm_YM193Core_add_comm_c

open YM193Core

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
