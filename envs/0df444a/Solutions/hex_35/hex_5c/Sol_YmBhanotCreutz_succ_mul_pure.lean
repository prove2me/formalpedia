-- Prove2me | solution 1 for YmBhanotCreutz.succ_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:43:37.633362+00:00
-- url     : https://prove2.me/submissions/4b859ecf-de6a-48c3-8028-d54458d91c32

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_ce.hex_8b.Thm_YmBhanotCreutz_add_assoc_pure
import Theorems.hex_d7.hex_37.Thm_YmBhanotCreutz_add_comm_pure

open YmBhanotCreutz

theorem solution (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.succ a * k + Nat.succ a = a * k + a + Nat.succ k
    rw [ih]
    change Nat.succ ((a * k + k) + a) = Nat.succ ((a * k + a) + k)
    apply congrArg Nat.succ
    rw [add_assoc_pure, add_comm_pure k a, ← add_assoc_pure]
