-- Prove2me | solution 1 for UnionClosedWojcik.binary_chord_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:10:58.98497+00:00
-- url     : https://prove2.me/submissions/55cfe851-0bc8-4307-9f3e-a607589b6b16

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
import Theorems.hex_3e.hex_79.Thm_UnionClosedWojcik_sBin_add_pow2
import Theorems.hex_5d.hex_fc.Thm_UnionClosedWojcik_sBin_pow2

namespace UnionClosedWojcik

private theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount]

private theorem succ_succ_le_two_pow (t : Nat) : (t + 1) + 1 ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => decide
  | succ u ih =>
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ (u + 1) := Nat.one_le_two_pow
    omega

end UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (t : Nat) (ht : 1 ≤ t) :
    ∀ k : Nat, k + 2 ≤ 2 ^ t → 2 * sBin (k + 1) ≤ t * k := by
  induction t with
  | zero => exact absurd ht (by decide)
  | succ t ih =>
    intro k hk
    cases t with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp [sBin, popcount_zero]
    | succ t' =>
      have hs : 1 ≤ t' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hpow : 2 ^ (t' + 1 + 1) = 2 ^ (t' + 1) + 2 ^ (t' + 1) := by rw [Nat.pow_succ]; omega
      rcases Nat.lt_or_ge (k + 1) (2 ^ (t' + 1)) with hlt | hge1
      · have h1 : k + 2 ≤ 2 ^ (t' + 1) := Nat.succ_le_of_lt hlt
        exact Nat.le_trans (ih hs k h1) (Nat.mul_le_mul_right k (Nat.le_succ _))
      · rcases Nat.eq_or_lt_of_le hge1 with h2 | hgt1
        · rw [← h2, sBin_pow2 (t' + 1)]
          have hpow_ge := succ_succ_le_two_pow t'
          have hmk : (t' + 1 + 1) * k + (t' + 1 + 1) = (t' + 1 + 1) * (k + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          rw [← h2] at hmk
          have hmul : (t' + 1 + 1) * 2 ^ (t' + 1) = (t' + 1) * 2 ^ (t' + 1) + 2 ^ (t' + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · have hge : 2 ^ (t' + 1) ≤ k := Nat.le_of_lt_succ hgt1
          let j := k - 2 ^ (t' + 1)
          have hkj : k = 2 ^ (t' + 1) + j := (Nat.add_sub_cancel' hge).symm
          have hj : j + 2 ≤ 2 ^ (t' + 1) := by omega
          have hkj1 : k + 1 = 2 ^ (t' + 1) + (j + 1) := by omega
          rw [hkj1, sBin_add_pow2 (t' + 1) (j + 1) (by omega)]
          have hs2 : 2 * sBin (2 ^ (t' + 1)) = (t' + 1) * 2 ^ (t' + 1) := sBin_pow2 (t' + 1)
          have hih := ih hs j hj
          have hrhs : (t' + 1 + 1) * k = (t' + 1) * 2 ^ (t' + 1) + 2 ^ (t' + 1) + (t' + 1) * j + j := by
            rw [hkj, Nat.add_mul, Nat.one_mul, Nat.mul_add]
            omega
          omega
