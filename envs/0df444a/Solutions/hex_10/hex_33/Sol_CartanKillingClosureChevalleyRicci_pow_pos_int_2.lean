-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.pow_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:18:31.099936+00:00
-- url     : https://prove2.me/submissions/5e746553-bacd-4b22-a107-528b16bff4e0

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution {a : Int} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := solution ha k
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha
