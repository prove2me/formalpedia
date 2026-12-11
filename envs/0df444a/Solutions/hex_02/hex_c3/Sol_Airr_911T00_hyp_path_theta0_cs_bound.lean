-- Prove2me | solution 1 for Airr_911T00.hyp_path_theta0_cs_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:47:21.244156+00:00
-- url     : https://prove2.me/submissions/b190232e-c7b5-4b39-a16f-4c687b5c0839

import Theorems.hex_e5.hex_db.Thm_Airr_911T00_mul_le_mul_both

open Airr_911T00

theorem solution (d n : Nat) (hd : 2 ≤ d) (hn : 3 ≤ n) :
    2 * ((d + 4) * n - 2) < 2 ^ d * (n * n) := by
  have hpow_ge : 2 * (d + 4) ≤ 2 ^ d * 3 := by
    induction d with
    | zero => omega
    | succ k ih =>
      by_cases hk : 2 ≤ k
      · have hk1 : 2 * (k + 4) ≤ 2 ^ k * 3 := ih hk
        have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        omega
      · have hk1 : k = 1 := by omega
        subst hk1
        decide
  have hstep1 : 2 * ((d + 4) * n) = (2 * (d + 4)) * n := (Nat.mul_assoc 2 (d + 4) n).symm
  have hstep2 : (2 * (d + 4)) * n ≤ (2 ^ d * 3) * n := Nat.mul_le_mul_right n hpow_ge
  have hn2 : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hstep3 : 2 ^ d * (3 * n) ≤ 2 ^ d * (n * n) := Nat.mul_le_mul_left (2 ^ d) hn2
  have hassoc : (2 ^ d * 3) * n = 2 ^ d * (3 * n) := Nat.mul_assoc (2 ^ d) 3 n
  have hcomb : 2 * ((d + 4) * n) ≤ 2 ^ d * (n * n) := by omega
  have hge : 2 ≤ (d + 4) * n := mul_le_mul_both (by omega : 1 ≤ d + 4) (by omega : 2 ≤ n)
  have hsub : 2 * ((d + 4) * n - 2) + 4 = 2 * ((d + 4) * n) := by omega
  omega
