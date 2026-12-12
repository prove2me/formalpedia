-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_ba_nonsingular_ten
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:19:39.917718+00:00
-- url     : https://prove2.me/submissions/570fd4b0-946d-4141-8c2c-7176cbf71cd2

import Theorems.hex_0c.hex_4e.Thm_FoldedCubeStarConesSNF_pow2_gt_d_plus_2

open FoldedCubeStarConesSNF

theorem solution (a eps d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (_hm : 2 ≤ m) (he : eps ≤ 1) :
    eps * (a - 1) * (d + 1) < 2 ^ (d + 1) * a := by
  have hgt : d + 2 < 2 ^ d := pow2_gt_d_plus_2 d hd
  have hp : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
  have h1 : d + 1 < 2 ^ (d + 1) := by omega
  have h2 : eps * (a - 1) ≤ a := by
    rcases Nat.eq_zero_or_pos eps with rfl | hpos
    · simp
    · have : eps = 1 := by omega
      subst this
      omega
  have h3 : eps * (a - 1) * (d + 1) ≤ a * (d + 1) := Nat.mul_le_mul_right (d + 1) h2
  have h4 : a * (d + 1) < a * 2 ^ (d + 1) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
  rw [Nat.mul_comm a (2 ^ (d + 1))] at h4
  omega
