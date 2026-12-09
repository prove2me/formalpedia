-- Prove2me | solution 1 for CartesianWedgeSNF.thm1_odd_cycle_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:21:54.469681+00:00
-- url     : https://prove2.me/submissions/3df8f640-bd6c-4461-84bb-13bb4fd18d32

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6
import Theorems.hex_84.hex_88.Thm_CartesianWedgeSNF_thm1_odd_cycle_square_identity

open CartesianWedgeSNF

theorem solution (h : Nat) :
    Nat.Coprime (2 * h + 1) (h * (h + 1)) := by
  rw [Nat.Coprime]
  have hd1 : Nat.gcd (2 * h + 1) (h * (h + 1)) ∣ (2 * h + 1) := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (2 * h + 1) (h * (h + 1)) ∣ (h * (h + 1)) := Nat.gcd_dvd_right _ _
  have hsq : Nat.gcd (2 * h + 1) (h * (h + 1)) ∣ ((2 * h + 1) * (2 * h + 1)) :=
    Nat.dvd_trans hd1 (Nat.dvd_mul_right _ _)
  have h4 : Nat.gcd (2 * h + 1) (h * (h + 1)) ∣ (4 * (h * (h + 1))) :=
    Nat.dvd_trans hd2 (Nat.dvd_mul_left _ _)
  have hsub : Nat.gcd (2 * h + 1) (h * (h + 1)) ∣
      ((2 * h + 1) * (2 * h + 1) - 4 * (h * (h + 1))) :=
    Nat.dvd_sub hsq h4
  have hone : (2 * h + 1) * (2 * h + 1) - 4 * (h * (h + 1)) = 1 := by
    have hid := thm1_odd_cycle_square_identity h
    omega
  rw [hone] at hsub
  exact Nat.dvd_one.mp hsub
