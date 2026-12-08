-- Prove2me | solution 1 for YM195.add_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:33:07.399754+00:00
-- url     : https://prove2.me/submissions/e68d9d64-1b99-40cb-86a7-01da588927a9

import Theorems.hex_97.hex_d9.Thm_YM195_add_assoc_z
import Theorems.hex_70.hex_00.Thm_YM195_add_comm_z

open YM195

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    calc
      (a + b) * Nat.succ k = (a + b) * k + (a + b) := rfl
      _ = (a * k + b * k) + (a + b) := congrArg (· + (a + b)) ih
      _ = a * k + (b * k + (a + b)) := add_assoc_z (a * k) (b * k) (a + b)
      _ = a * k + ((b * k + a) + b) := congrArg (a * k + ·) (add_assoc_z (b * k) a b).symm
      _ = a * k + ((a + b * k) + b) := congrArg (fun x => a * k + (x + b)) (add_comm_z (b * k) a)
      _ = a * k + (a + (b * k + b)) := congrArg (a * k + ·) (add_assoc_z a (b * k) b)
      _ = (a * k + a) + (b * k + b) := (add_assoc_z (a * k) a (b * k + b)).symm
