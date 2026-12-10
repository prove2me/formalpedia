-- Prove2me | solution 2 for YmActionUniversality.mul_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:48:53.945171+00:00
-- url     : https://prove2.me/submissions/d8b217a0-1a6a-4c25-a7f0-2c4a3b80340f

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_24.hex_59.Thm_YmActionUniversality_mul_zero_pure
import Theorems.hex_43.hex_f3.Thm_YmActionUniversality_succ_mul_pure
import Theorems.hex_61.hex_08.Thm_YmActionUniversality_zero_mul_pure

open YmActionUniversality

theorem solution (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => rw [mul_zero_pure, zero_mul_pure]
  | succ k ih =>
    change a * k + a = Nat.succ k * a
    rw [succ_mul_pure, ih]
