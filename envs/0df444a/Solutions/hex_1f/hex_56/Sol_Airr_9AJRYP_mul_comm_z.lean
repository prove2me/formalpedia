-- Prove2me | solution 1 for Airr_9AJRYP.mul_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:33:28.063568+00:00
-- url     : https://prove2.me/submissions/d4635527-c37c-4e07-bc59-65593de396f0

import Theorems.hex_6a.hex_3e.Thm_Airr_9AJRYP_add_mul_z
import Theorems.hex_34.hex_09.Thm_Airr_9AJRYP_one_mul_z

open Airr_9AJRYP

theorem solution (a b : Nat) : a * b = b * a := by
  induction b with
  | zero =>
    induction a with
    | zero => rfl
    | succ k ih => exact ih
  | succ k ih =>
    calc
      a * (k + 1) = a * k + a := rfl
      _ = k * a + a := congrArg (· + a) ih
      _ = k * a + 1 * a := congrArg (k * a + ·) (one_mul_z a).symm
      _ = (k + 1) * a := (add_mul_z k 1 a).symm
