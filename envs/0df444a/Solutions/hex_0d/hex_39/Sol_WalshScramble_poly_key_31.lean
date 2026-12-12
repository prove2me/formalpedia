-- Prove2me | solution 1 for WalshScramble.poly_key_31
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:39:58.00763+00:00
-- url     : https://prove2.me/submissions/b494cde1-c310-4b4a-a26f-aa7fc8d114b4

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (2 * m + 1) * (2 * m + 1) * (31 * m + 40) ≤ 4 * ((m + 1) * (m + 1)) * (31 * m + 9) := by
  have hL : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have h1 : 2 * m * (2 * m) = 4 * (m * m) := by
      calc 2 * m * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc 2 m (2 * m)
        _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
        _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
    omega
  have hR : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [hL, hR]
  have c_mul : ∀ a b : Nat, a * (m * m) * (b * m) = (a * b) * (m * m * m) := by
    intro a b
    calc a * (m * m) * (b * m)
        = a * ((m * m) * (b * m)) := Nat.mul_assoc _ _ _
      _ = a * (b * (m * m * m)) := by rw [Nat.mul_left_comm (m * m) b m]
      _ = (a * b) * (m * m * m) := (Nat.mul_assoc a b _).symm
  have c_mul2 : ∀ a b : Nat, a * m * (b * m) = (a * b) * (m * m) := by
    intro a b
    calc a * m * (b * m)
        = a * (m * (b * m)) := Nat.mul_assoc _ _ _
      _ = a * (b * (m * m)) := by rw [Nat.mul_left_comm m b m]
      _ = (a * b) * (m * m) := (Nat.mul_assoc a b _).symm
  have hA : (4 * (m * m) + 4 * m + 1) * (31 * m + 40) =
            124 * (m * m * m) + 284 * (m * m) + 191 * m + 40 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
    have h1 := c_mul 4 31
    have h2 : 4 * (m * m) * 40 = 160 * (m * m) := by
      rw [Nat.mul_comm (4 * (m * m)) 40, ← Nat.mul_assoc]
    have h3 := c_mul2 4 31
    have h4 : 4 * m * 40 = 160 * m := by
      rw [Nat.mul_comm (4 * m) 40, ← Nat.mul_assoc]
    omega
  have hB : 4 * (m * m + 2 * m + 1) * (31 * m + 9) =
            124 * (m * m * m) + 284 * (m * m) + 196 * m + 36 := by
    have h4 : 4 * (m * m + 2 * m + 1) = 4 * (m * m) + 8 * m + 4 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have h42 : 4 * (2 * m) = 8 * m := by rw [← Nat.mul_assoc]
      omega
    rw [h4, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have h1 := c_mul 4 31
    have h2 : 4 * (m * m) * 9 = 36 * (m * m) := by
      rw [Nat.mul_comm (4 * (m * m)) 9, ← Nat.mul_assoc]
    have h3 := c_mul2 8 31
    have h5 : 8 * m * 9 = 72 * m := by
      rw [Nat.mul_comm (8 * m) 9, ← Nat.mul_assoc]
    have h6 : 4 * (31 * m) = 124 * m := by rw [← Nat.mul_assoc]
    omega
  omega
