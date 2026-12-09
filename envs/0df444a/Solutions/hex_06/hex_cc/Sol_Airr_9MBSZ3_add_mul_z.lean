-- Prove2me | solution 1 for Airr_9MBSZ3.add_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:59:43.698963+00:00
-- url     : https://prove2.me/submissions/0e6c50b1-5f9f-4bcd-a078-a656b27afec4

import Theorems.hex_b4.hex_2a.Thm_Airr_9MBSZ3_add_comm_z

open Airr_9MBSZ3

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 =>
    have ih := solution a b c
    calc
      (a + b) * (c + 1) = (a + b) * c + (a + b) := rfl
      _ = (a * c + b * c) + (a + b) := congrArg (· + (a + b)) ih
      _ = a * c + (b * c + (a + b)) := Nat.add_assoc _ _ _
      _ = a * c + ((b * c + a) + b) := congrArg (a * c + ·) (Nat.add_assoc _ _ _).symm
      _ = a * c + ((a + b * c) + b) := congrArg (fun t => a * c + (t + b)) (add_comm_z (b * c) a)
      _ = a * c + (a + (b * c + b)) := congrArg (a * c + ·) (Nat.add_assoc _ _ _)
      _ = (a * c + a) + (b * c + b) := (Nat.add_assoc _ _ _).symm
