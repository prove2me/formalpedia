-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_ba_nonsingular_strong
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:22:14.911+00:00
-- url     : https://prove2.me/submissions/6c453238-d4b3-4eb6-a3fc-ec3f5eb6d517

import Theorems.hex_e0.hex_9a.Thm_HypercubeStarConesSNF_pow2_gt_succ

open HypercubeStarConesSNF

theorem solution (a d m : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    (a - 1) * ((d + 1) * (d + 1) * m - d * d) < 2 ^ d * a * ((d + 2) * m - d) := by
  have hp : d + 2 ≤ 2 ^ d := pow2_gt_succ d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : (2 + k + 1) * (2 + k + 1) * (2 + r) - (2 + k) * (2 + k) <
      (2 + k + 2) * ((2 + k + 2) * (2 + r) - (2 + k)) := by
    have hk4 : 2 + k + 2 = k + 4 := by omega
    have hk3 : 2 + k + 1 = k + 3 := by omega
    have hk2d : 2 + k = k + 2 := by omega
    have hL1 : (2 + k + 1) * (2 + k + 1) = k * k + 6 * k + 9 := by
      rw [hk3, Nat.add_mul k 3 (k + 3), Nat.mul_add k k 3, Nat.mul_add 3 k 3]; omega
    have hL2 : (2 + k) * (2 + k) = k * k + 4 * k + 4 := by
      rw [hk2d, Nat.add_mul k 2 (k + 2), Nat.mul_add k k 2, Nat.mul_add 2 k 2]; omega
    have hL3 : (k * k + 6 * k + 9) * (2 + r) = (k * k + 6 * k + 9) * r + 2 * (k * k + 6 * k + 9) := by
      rw [Nat.mul_add (k * k + 6 * k + 9) 2 r]; omega
    have hsub : (2 + k + 2) * (2 + r) - (2 + k) = (k + 4) * r + (k + 6) := by
      rw [hk4, Nat.mul_add (k + 4) 2 r]; omega
    have hR : (2 + k + 2) * ((k + 4) * r + (k + 6)) =
        (k * k + 8 * k + 16) * r + (k * k + 10 * k + 24) := by
      rw [hk4, Nat.mul_add (k + 4) ((k + 4) * r) (k + 6)]
      have hkr : (k + 4) * ((k + 4) * r) = ((k + 4) * (k + 4)) * r := (Nat.mul_assoc _ _ _).symm
      have hk1 : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by
        rw [Nat.add_mul k 4 (k + 4), Nat.mul_add k k 4, Nat.mul_add 4 k 4]; omega
      have hk2 : (k + 4) * (k + 6) = k * k + 10 * k + 24 := by
        rw [Nat.add_mul k 4 (k + 6), Nat.mul_add k k 6, Nat.mul_add 4 k 6]; omega
      rw [hkr, hk1, hk2]
    rw [hL1, hL2, hL3, hsub, hR]
    have hmul : (k * k + 6 * k + 9) * r ≤ (k * k + 8 * k + 16) * r :=
      Nat.mul_le_mul_right r (by omega)
    omega
  have h2 : (2 + k + 2) * ((2 + k + 2) * (2 + r) - (2 + k)) ≤
      2 ^ (2 + k) * ((2 + k + 2) * (2 + r) - (2 + k)) :=
    Nat.mul_le_mul_right _ hp
  have h3 : (a - 1) * ((2 + k + 1) * (2 + k + 1) * (2 + r) - (2 + k) * (2 + k)) ≤
      a * ((2 + k + 1) * (2 + k + 1) * (2 + r) - (2 + k) * (2 + k)) :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : a * ((2 + k + 1) * (2 + k + 1) * (2 + r) - (2 + k) * (2 + k)) <
      a * (2 ^ (2 + k) * ((2 + k + 2) * (2 + r) - (2 + k))) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le h1 h2) (by omega)
  have h5 : a * (2 ^ (2 + k) * ((2 + k + 2) * (2 + r) - (2 + k))) =
      2 ^ (2 + k) * a * ((2 + k + 2) * (2 + r) - (2 + k)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a (2 ^ (2 + k))]
  omega
