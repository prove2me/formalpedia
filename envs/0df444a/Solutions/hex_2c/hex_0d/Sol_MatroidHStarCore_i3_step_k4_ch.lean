-- Prove2me | solution 1 for MatroidHStarCore.i3_step_k4_ch
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:41:12.404888+00:00
-- url     : https://prove2.me/submissions/cdb44aee-ebbe-4442-a91b-ce822a0eeef3

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (hn : 59 ≤ n) :
    (n + 1) * (n - 4) * ((n + 1) * (n - 4)) < 2 * ((n - 2) * (n - 7) * ((n - 2) * (n - 7))) := by
  -- Stronger: (n+1)*(n-4) * 5 < 7 * (n-2)*(n-7) since 49 < 50 = 2*25!
  have hlin : 5 * ((n + 1) * (n - 4)) < 7 * ((n - 2) * (n - 7)) := by
    let m := n - 7
    have hm : 52 ≤ m := by omega
    have hsq : 52 * m ≤ m * m := Nat.mul_le_mul_right m hm
    have hL : (n + 1) * (n - 4) = m * m + 11 * m + 24 := by
      have e1 : n + 1 = m + 8 := by omega
      have e2 : n - 4 = m + 3 := by omega
      rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hR : (n - 2) * (n - 7) = m * m + 5 * m := by
      have e1 : n - 2 = m + 5 := by omega
      have e2 : n - 7 = m := by omega
      rw [e1, e2, Nat.add_mul]
    rw [hL, hR]; omega
  have hsq2 := Nat.mul_lt_mul_of_lt_of_lt hlin hlin
  have hL2 : 5 * ((n + 1) * (n - 4)) * (5 * ((n + 1) * (n - 4))) =
      25 * ((n + 1) * (n - 4) * ((n + 1) * (n - 4))) := by
    have : (25 : Nat) = 5 * 5 := rfl
    rw [this]; ac_rfl
  have hR2 : 7 * ((n - 2) * (n - 7)) * (7 * ((n - 2) * (n - 7))) =
      49 * ((n - 2) * (n - 7) * ((n - 2) * (n - 7))) := by
    have : (49 : Nat) = 7 * 7 := rfl
    rw [this]; ac_rfl
  rw [hL2, hR2] at hsq2
  omega
