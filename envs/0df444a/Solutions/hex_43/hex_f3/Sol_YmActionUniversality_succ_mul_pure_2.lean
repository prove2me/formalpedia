-- Prove2me | solution 2 for YmActionUniversality.succ_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:48:37.381936+00:00
-- url     : https://prove2.me/submissions/ecbf7dce-5323-4be6-be6a-1e35d815fe99

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_77.hex_8c.Thm_YmActionUniversality_add_assoc_pure
import Theorems.hex_86.hex_52.Thm_YmActionUniversality_add_comm_pure

open YmActionUniversality

theorem solution (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.succ a * k + Nat.succ a = a * k + a + Nat.succ k
    rw [ih]
    change Nat.succ ((a * k + k) + a) = Nat.succ ((a * k + a) + k)
    apply congrArg Nat.succ
    rw [add_assoc_pure, add_comm_pure k a, ← add_assoc_pure]
