-- Prove2me | solution 1 for YM228.pigeonhole_second_eigenvalue_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:22:10.552774+00:00
-- url     : https://prove2.me/submissions/9a50137a-85ea-4249-bded-b01c973446db

import Theorems.hex_a9.hex_64.Thm_YM228_add_mul_z
import Theorems.hex_11.hex_ee.Thm_YM228_le_of_add_le_add_left_z
import Theorems.hex_72.hex_8a.Thm_YM228_le_total_z

open YM228

theorem solution (a b M : Nat) (h : a + b <= 6 * M) :
    (a <= 3 * M) ∨ (b <= 3 * M) := by
  match le_total_z a (3 * M) with
  | Or.inl ha => exact Or.inl ha
  | Or.inr hge =>
    apply Or.inr
    have h6 : 6 * M = 3 * M + 3 * M := by
      have h33 : (6 : Nat) = 3 + 3 := rfl
      rw [h33, add_mul_z]
    rw [h6] at h
    have h1 : 3 * M + b <= a + b := Nat.add_le_add_right hge b
    have h2 : 3 * M + b <= 3 * M + 3 * M := Nat.le_trans h1 h
    exact le_of_add_le_add_left_z h2
