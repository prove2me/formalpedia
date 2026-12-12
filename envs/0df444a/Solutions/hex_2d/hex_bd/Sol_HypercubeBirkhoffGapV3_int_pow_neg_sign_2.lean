-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.int_pow_neg_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:36:23.339364+00:00
-- url     : https://prove2.me/submissions/f95160d7-97ff-4851-a77c-8257b2bf3c48

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (x : Int) (hx : x < 0) (n : Nat) :
    (n % 2 = 0 → 0 < x ^ n) ∧ (n % 2 = 1 → x ^ n < 0) := by
  induction n with
  | zero => exact ⟨fun _ => by simp, fun h => by omega⟩
  | succ n ih =>
    rw [Int.pow_succ]
    constructor
    · intro hev
      have hodd : n % 2 = 1 := by omega
      have h1 : x ^ n < 0 := ih.2 hodd
      have hp := Int.mul_pos (by omega : 0 < -(x ^ n)) (by omega : 0 < -x)
      have heq : (-(x ^ n)) * (-x) = x ^ n * x := by grind
      omega
    · intro hodd
      have hev : n % 2 = 0 := by omega
      have h1 : 0 < x ^ n := ih.1 hev
      have hp := Int.mul_pos h1 (by omega : 0 < -x)
      have heq : x ^ n * (-x) = -(x ^ n * x) := by grind
      omega
