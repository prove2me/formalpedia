-- Prove2me | solution 2 for LiebMarcus.thm_mixed_packing_beats_matching_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:45:09.023488+00:00
-- url     : https://prove2.me/submissions/074be4f1-5894-4243-80fb-24da1fd098dc

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (n : Nat) (hn : 5 ≤ n) :
    n * (n - 1) < 2 * ((2 * n) / 3) * (2 * ((n + 1) / 2) - 1) := by
  have hdiv : n = 6 * (n / 6) + n % 6 := by omega
  have hr : n % 6 < 6 := by omega
  generalize n / 6 = q at hdiv
  generalize n % 6 = r at hdiv hr
  have mul_sq : ∀ a b : Nat, (a * q) * (b * q) = (a * b) * (q * q) := by
    intro a b
    rw [Nat.mul_assoc a q (b * q), ← Nat.mul_assoc q b q, Nat.mul_comm q b,
        Nat.mul_assoc b q q, ← Nat.mul_assoc a b (q * q)]
  match r, hr, hdiv with
  | 0, _, h =>
    subst h
    have hq : 1 ≤ q := by omega
    have h1 : (2 * (6 * q + 0)) / 3 = 4 * q := by omega
    have h2 : (6 * q + 0 + 1) / 2 = 3 * q := by omega
    rw [h1, h2]
    have hpos : 0 < 6 * q - 1 := by omega
    have hL : (6 * q + 0) * (6 * q + 0 - 1) = (6 * q) * (6 * q - 1) := by simp only [Nat.add_zero]
    have hR : 2 * (4 * q) * (2 * (3 * q) - 1) = (8 * q) * (6 * q - 1) := by
      have : 2 * (4 * q) = 8 * q := by omega
      have : 2 * (3 * q) - 1 = 6 * q - 1 := by omega
      rw [‹2 * (4 * q) = 8 * q›, ‹2 * (3 * q) - 1 = 6 * q - 1›]
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
  | 1, _, h =>
    subst h
    have hq : 1 ≤ q := by omega
    have h1 : (2 * (6 * q + 1)) / 3 = 4 * q := by omega
    have h2 : (6 * q + 1 + 1) / 2 = 3 * q + 1 := by omega
    rw [h1, h2]
    have hL : (6 * q + 1) * (6 * q + 1 - 1) = 36 * (q * q) + 6 * q := by
      have e : 6 * q + 1 - 1 = 6 * q := by omega
      rw [e, Nat.add_mul, Nat.one_mul, mul_sq 6 6]
    have hR : 2 * (4 * q) * (2 * (3 * q + 1) - 1) = 48 * (q * q) + 8 * q := by
      have e1 : 2 * (4 * q) = 8 * q := by omega
      have e2 : 2 * (3 * q + 1) - 1 = 6 * q + 1 := by omega
      rw [e1, e2, Nat.mul_add, Nat.mul_one, mul_sq 8 6]
    rw [hL, hR]
    have hqq : 1 ≤ q * q := Nat.mul_le_mul hq hq
    omega
  | 2, _, h =>
    subst h
    have hq : 1 ≤ q := by omega
    have h1 : (2 * (6 * q + 2)) / 3 = 4 * q + 1 := by omega
    have h2 : (6 * q + 2 + 1) / 2 = 3 * q + 1 := by omega
    rw [h1, h2]
    have hL : (6 * q + 2) * (6 * q + 2 - 1) = 36 * (q * q) + 18 * q + 2 := by
      have e : 6 * q + 2 - 1 = 6 * q + 1 := by omega
      rw [e, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, mul_sq 6 6]; omega
    have hR : 2 * (4 * q + 1) * (2 * (3 * q + 1) - 1) = 48 * (q * q) + 20 * q + 2 := by
      have e1 : 2 * (4 * q + 1) = 8 * q + 2 := by omega
      have e2 : 2 * (3 * q + 1) - 1 = 6 * q + 1 := by omega
      rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, mul_sq 8 6]; omega
    rw [hL, hR]
    have hqq : 1 ≤ q * q := Nat.mul_le_mul hq hq
    omega
  | 3, _, h =>
    subst h
    have hq : 1 ≤ q := by omega
    have h1 : (2 * (6 * q + 3)) / 3 = 4 * q + 2 := by omega
    have h2 : (6 * q + 3 + 1) / 2 = 3 * q + 2 := by omega
    rw [h1, h2]
    have hL : (6 * q + 3) * (6 * q + 3 - 1) = 36 * (q * q) + 30 * q + 6 := by
      have e : 6 * q + 3 - 1 = 6 * q + 2 := by omega
      rw [e, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq 6 6]; omega
    have hR : 2 * (4 * q + 2) * (2 * (3 * q + 2) - 1) = 48 * (q * q) + 48 * q + 12 := by
      have e1 : 2 * (4 * q + 2) = 8 * q + 4 := by omega
      have e2 : 2 * (3 * q + 2) - 1 = 6 * q + 3 := by omega
      rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq 8 6]; omega
    rw [hL, hR]
    omega
  | 4, _, h =>
    subst h
    have hq : 1 ≤ q := by omega
    have h1 : (2 * (6 * q + 4)) / 3 = 4 * q + 2 := by omega
    have h2 : (6 * q + 4 + 1) / 2 = 3 * q + 2 := by omega
    rw [h1, h2]
    have hL : (6 * q + 4) * (6 * q + 4 - 1) = 36 * (q * q) + 42 * q + 12 := by
      have e : 6 * q + 4 - 1 = 6 * q + 3 := by omega
      rw [e, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq 6 6]; omega
    have hR : 2 * (4 * q + 2) * (2 * (3 * q + 2) - 1) = 48 * (q * q) + 48 * q + 12 := by
      have e1 : 2 * (4 * q + 2) = 8 * q + 4 := by omega
      have e2 : 2 * (3 * q + 2) - 1 = 6 * q + 3 := by omega
      rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq 8 6]; omega
    rw [hL, hR]
    have hqq : 1 ≤ q * q := Nat.mul_le_mul hq hq
    omega
  | 5, _, h =>
    subst h
    have h1 : (2 * (6 * q + 5)) / 3 = 4 * q + 3 := by omega
    have h2 : (6 * q + 5 + 1) / 2 = 3 * q + 3 := by omega
    rw [h1, h2]
    have hL : (6 * q + 5) * (6 * q + 5 - 1) = 36 * (q * q) + 54 * q + 20 := by
      have e : 6 * q + 5 - 1 = 6 * q + 4 := by omega
      rw [e, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq 6 6]; omega
    have hR : 2 * (4 * q + 3) * (2 * (3 * q + 3) - 1) = 48 * (q * q) + 76 * q + 30 := by
      have e1 : 2 * (4 * q + 3) = 8 * q + 6 := by omega
      have e2 : 2 * (3 * q + 3) - 1 = 6 * q + 5 := by omega
      rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add, mul_sq 8 6]; omega
    rw [hL, hR]
    omega
