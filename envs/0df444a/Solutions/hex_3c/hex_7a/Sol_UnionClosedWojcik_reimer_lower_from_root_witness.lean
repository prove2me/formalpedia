-- Prove2me | solution 1 for UnionClosedWojcik.reimer_lower_from_root_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:12:15.960836+00:00
-- url     : https://prove2.me/submissions/23ce4734-18a3-4693-8e7d-3d56def0fcb3

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

namespace UnionClosedWojcik

private theorem pow_lt_pow_left_pos (a b k : Nat) (hk : 1 ≤ k) (h : a < b) : a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => simpa using h
    | succ k'' =>
      have hih := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hpos : 0 < b := by omega
      have h1 : a ^ (k'' + 1) * a ≤ a ^ (k'' + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
      have h2 : a ^ (k'' + 1) * b < b ^ (k'' + 1) * b := Nat.mul_lt_mul_of_pos_right hih hpos
      exact Nat.lt_of_le_of_lt h1 h2

end UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (m S R p q : Nat)
    (hm : 1 ≤ m) (_hp : 1 ≤ p)
    (hqR : 2 * (R - 1) * p ≤ q * m)
    (hroot : 2 ^ q < m ^ p)
    (hreimer : m ^ m ≤ 2 ^ (2 * S)) :
    R ≤ S := by
  cases R with
  | zero => exact Nat.zero_le S
  | succ R' =>
    have h1 : 2 ^ (2 * R' * p) ≤ 2 ^ (q * m) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hqR
    have h2 : 2 ^ (q * m) < m ^ (p * m) := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact pow_lt_pow_left_pos (2 ^ q) (m ^ p) m hm hroot
    have h3 : m ^ (p * m) ≤ 2 ^ (2 * S * p) := by
      rw [Nat.mul_comm p m, Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left hreimer p
    have hlt : 2 ^ (2 * R' * p) < 2 ^ (2 * S * p) :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 h2) h3
    by_cases hle : R' + 1 ≤ S
    · exact hle
    · have hge : 2 * S * p ≤ 2 * R' * p := Nat.mul_le_mul_right p (by omega)
      have hpow : 2 ^ (2 * S * p) ≤ 2 ^ (2 * R' * p) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
      omega
