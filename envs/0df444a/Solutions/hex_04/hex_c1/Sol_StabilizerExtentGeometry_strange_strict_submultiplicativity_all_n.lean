-- Prove2me | solution 1 for StabilizerExtentGeometry.strange_strict_submultiplicativity_all_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:02:54.693334+00:00
-- url     : https://prove2.me/submissions/2416b46d-4656-4b9d-80ee-db3d76bcd633

import Mathlib.Tactic

theorem solution :
    ∀ n : Nat, 2 ≤ n → 3 ^ (n / 2) * 2 ^ (n % 2) < 2 ^ n := by
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ n = 2 * q + r := ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 2).symm⟩
  have h1 : (2 * q + r) / 2 = q := by omega
  have h2 : (2 * q + r) % 2 = r := by omega
  rw [h1, h2]
  have hq : 1 ≤ q ∨ r = 0 := by omega
  have h3 : 3 ^ q < 4 ^ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have : 2 ^ (2 * q + r) = 4 ^ q * 2 ^ r := by
    rw [pow_add, pow_mul]; norm_num
  rw [this]
  exact Nat.mul_lt_mul_of_pos_right h3 (by positivity)
