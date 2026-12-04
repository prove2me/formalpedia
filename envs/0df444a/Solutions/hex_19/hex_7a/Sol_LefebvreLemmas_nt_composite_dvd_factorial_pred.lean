-- Prove2me | solution 1 for LefebvreLemmas.nt_composite_dvd_factorial_pred
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T07:45:35.929002+00:00
-- url     : https://prove2.me/submissions/3576a3fa-80fb-4ca1-90fe-5052834cbe48

import Mathlib

set_option autoImplicit false

private lemma mul_dvd_fact {a b : ℕ} (ha : 0 < a) (hab : a < b) : a * b ∣ b.factorial := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [Nat.factorial_succ, mul_comm a]
  exact mul_dvd_mul_left _ (Nat.dvd_factorial ha (by omega))

theorem solution (n : ℕ) (h1 : 1 < n) (hn : ¬ n.Prime) (h4 : n ≠ 4) : n ∣ (n - 1).factorial := by
  have ha : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
  obtain ⟨b, hb⟩ : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
  set a := n.minFac
  have hab : a ≤ b := by nlinarith
  rcases hab.lt_or_eq with hlt | heq
  · have hbn' : b < n := by nlinarith
    have hbn : b ≤ n - 1 := by omega
    rw [hb] at hbn ⊢
    exact (mul_dvd_fact (by omega) hlt).trans (Nat.factorial_dvd_factorial hbn)
  · subst heq
    have ha3 : 3 ≤ a := by
      by_contra hc
      have : a = 2 := by omega
      rw [this] at hb; omega
    have h2' : 2 * a < n := by nlinarith
    have h2 : 2 * a ≤ n - 1 := by omega
    rw [hb] at h2 ⊢
    exact (Nat.mul_dvd_mul_left a (dvd_mul_left a 2)).trans
      ((mul_dvd_fact (by omega) (by omega)).trans (Nat.factorial_dvd_factorial h2))
