-- Prove2me | solution 1 for YM190.succ_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:48:40.773231+00:00
-- url     : https://prove2.me/submissions/8b2821ae-5036-494f-ad2c-684bed3be65d

import Theorems.hex_84.hex_25.Thm_YM190_add_assoc_c
import Theorems.hex_c4.hex_62.Thm_YM190_add_comm_c

open YM190

theorem solution (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.succ a * k + Nat.succ a = a * k + a + Nat.succ k
    rw [ih]
    change (a * k + k) + Nat.succ a = (a * k + a) + Nat.succ k
    change Nat.succ ((a * k + k) + a) = Nat.succ ((a * k + a) + k)
    exact congrArg Nat.succ (by rw [add_assoc_c, add_comm_c k a, ← add_assoc_c])
