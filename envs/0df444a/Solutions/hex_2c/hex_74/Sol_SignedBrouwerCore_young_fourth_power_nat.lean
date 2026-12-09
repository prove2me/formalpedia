-- Prove2me | solution 1 for SignedBrouwerCore.young_fourth_power_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:38:14.559882+00:00
-- url     : https://prove2.me/submissions/8ecc6bda-ef05-4126-a1a6-3e7db7aa0204

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7
import Theorems.hex_5b.hex_d2.Thm_SignedBrouwerCore_am_gm_nat

open SignedBrouwerCore

theorem solution (A B : Nat) :
    4 * (A * A * A) * B ≤ 3 * (A * A * A * A) + B * B * B * B := by
  have h1 := am_gm_nat (A * A) (A * B)
  have h2 := am_gm_nat (A * A) (B * B)
  have m1 : 2 * (A * A) * (A * B) = 2 * (A * A * A * B) := by
    simp only [Nat.mul_assoc]
  have m2 : (A * A) * (A * A) = A * A * A * A := by
    simp only [Nat.mul_assoc]
  have m3 : (A * B) * (A * B) = A * A * (B * B) := by
    calc (A * B) * (A * B) = A * (B * (A * B)) := Nat.mul_assoc _ _ _
      _ = A * ((B * A) * B) := by rw [Nat.mul_assoc B A B]
      _ = A * ((A * B) * B) := by rw [Nat.mul_comm B A]
      _ = A * (A * (B * B)) := by rw [Nat.mul_assoc A B B]
      _ = A * A * (B * B) := (Nat.mul_assoc A A (B * B)).symm
  have m4 : 2 * (A * A) * (B * B) = 2 * (A * A * (B * B)) := Nat.mul_assoc 2 (A * A) (B * B)
  have m5 : (B * B) * (B * B) = B * B * B * B := by
    simp only [Nat.mul_assoc]
  have m6 : 4 * (A * A * A) * B = 4 * (A * A * A * B) := Nat.mul_assoc 4 (A * A * A) B
  rw [m1, m2, m3] at h1
  rw [m4, m2, m5] at h2
  omega
