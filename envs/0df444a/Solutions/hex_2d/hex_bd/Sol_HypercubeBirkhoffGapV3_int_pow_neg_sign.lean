-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.int_pow_neg_sign
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:32:09.354252+00:00
-- url     : https://prove2.me/submissions/90b61211-a329-4d7d-9af3-284e01875c39

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem solution (x : Int) (hx : x < 0) (n : Nat) :
    (n % 2 = 0 → 0 < x ^ n) ∧ (n % 2 = 1 → x ^ n < 0) := by
  have key : ∀ m : Nat, 0 < x ^ (2 * m) ∧ x ^ (2 * m + 1) < 0 := by
    intro m
    induction m with
    | zero => simp only [Nat.mul_zero, Nat.zero_add, Int.pow_zero, Int.pow_one]; exact ⟨by decide, hx⟩
    | succ m ih =>
      have h1 : x ^ (2 * (m + 1)) = x ^ (2 * m) * (x * x) := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Int.pow_succ, Int.pow_succ, Int.mul_assoc]
      have h2 : 0 < x * x := Int.mul_pos_of_neg_of_neg hx hx
      have h3 : 0 < x ^ (2 * (m + 1)) := by rw [h1]; exact Int.mul_pos ih.1 h2
      refine ⟨h3, ?_⟩
      rw [Int.pow_succ]; exact Int.mul_neg_of_pos_of_neg h3 hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (key (n / 2)).1; rwa [show 2 * (n / 2) = n by omega] at this
  · have := (key (n / 2)).2; rwa [show 2 * (n / 2) + 1 = n by omega] at this
