-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.biased_krawtchouk_pascal_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:02:43.547123+00:00
-- url     : https://prove2.me/submissions/0aefeb10-0862-402c-9062-2a34304d1c3c

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_04.hex_b1.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_zero_right

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b n : Nat) :
    ∀ k : Nat,
      (a + b) * biasedSum a b n k =
      b * biasedSum a b (n + 1) k + binom n k * a ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    unfold biasedSum
    rw [binom_zero_right, binom_zero_right, Nat.pow_one, Nat.mul_one, Nat.mul_one, Nat.one_mul, Nat.add_comm]
  | succ j ih =>
    change (a + b) * (b * biasedSum a b n j + binom n (j + 1) * a ^ (j + 1)) =
      b * (b * biasedSum a b (n + 1) j + binom (n + 1) (j + 1) * a ^ (j + 1)) +
      binom n (j + 1) * a ^ (j + 2)
    have hpas : binom (n + 1) (j + 1) = binom n j + binom n (j + 1) := rfl
    rw [hpas, Nat.mul_add, Nat.mul_left_comm (a + b) b (biasedSum a b n j), ih]
    rw [Nat.mul_add b, Nat.add_mul (binom n j) (binom n (j + 1)), Nat.mul_add b, Nat.mul_add b]
    have hsplit : (a + b) * (binom n (j + 1) * a ^ (j + 1)) =
        binom n (j + 1) * a ^ (j + 2) + b * (binom n (j + 1) * a ^ (j + 1)) := by
      rw [Nat.add_mul]
      congr 1
      rw [Nat.mul_left_comm a (binom n (j + 1)) (a ^ (j + 1)), ← Nat.pow_succ']
    rw [hsplit]
    omega
