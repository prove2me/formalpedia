-- Prove2me | solution 1 for LefebvreVariations.jesmanowicz_three_four_five
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:52:00.441703+00:00
-- url     : https://prove2.me/submissions/5a674782-350d-4ba2-9c92-702b63e90818

import Mathlib


theorem jes345_z_even (x y z : ℕ) (hx : 1 ≤ x) (h : 3 ^ x + 4 ^ y = 5 ^ z) : Even z := by
  rcases Nat.even_or_odd z with he | ⟨k, rfl⟩
  · exact he
  · exfalso
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    have h1 : 3 ^ (x' + 1) % 3 = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
    have h2 : 4 ^ y % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have h3 : 5 ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have := congrArg (· % 3) h
    rw [Nat.add_mod, h1, h2, h3] at this
    norm_num at this

theorem jes345_x_even (x y z : ℕ) (hy : 1 ≤ y) (h : 3 ^ x + 4 ^ y = 5 ^ z) : Even x := by
  rcases Nat.even_or_odd x with he | ⟨k, rfl⟩
  · exact he
  · exfalso
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    have h1 : 4 ^ (y' + 1) % 4 = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ _
    have h2 : 5 ^ z % 4 = 1 := by rw [Nat.pow_mod]; norm_num
    have h3 : 3 ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have := congrArg (· % 4) h
    rw [Nat.add_mod, h1, h2, h3] at this
    norm_num at this

/-- From `3^x = a * (a + 2 * 2^y)` with `x ≥ 1`, the smaller factor is `1`. -/
theorem jes345_factor_one (x y a : ℕ) (h : 3 ^ x = a * (a + 2 * 2 ^ y)) : a = 1 := by
  have p3 : Nat.Prime 3 := Nat.prime_three
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow p3).1 (Dvd.intro _ h.symm)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow p3).1 (Dvd.intro_left _ h.symm)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simpa using hi
  · exfalso
    have hj0 : j ≠ 0 := by
      rintro rfl
      have : 2 ≤ 2 * 2 ^ y := by have := Nat.one_le_two_pow (n := y); omega
      simp at hj; omega
    have d1 : 3 ∣ a := hi ▸ dvd_pow_self 3 hi0.ne'
    have d2 : 3 ∣ a + 2 * 2 ^ y := hj ▸ dvd_pow_self 3 hj0
    have d3 : 3 ∣ 2 ^ (y + 1) := by
      rw [pow_succ, mul_comm]; exact (Nat.dvd_add_right d1).1 d2
    have := (Nat.prime_dvd_prime_iff_eq p3 Nat.prime_two).1 (p3.dvd_of_dvd_pow d3)
    omega

/-- `s * (s + 2) = 2^n` forces `s = 2`. -/
theorem jes345_two_pow (s n : ℕ) (h : s * (s + 2) = 2 ^ n) : s = 2 := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow p2).1 (Dvd.intro _ h)
  obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow p2).1 (Dvd.intro_left _ h)
  rcases c with _ | _ | c
  · obtain rfl : s = 1 := by simpa using hc
    rcases n with _ | n
    · norm_num at h
    · rw [pow_succ] at h; omega
  · simpa using hc
  · exfalso
    have := Nat.one_le_two_pow (n := c)
    have hs : s = 4 * 2 ^ c := by rw [hc]; ring
    rcases d with _ | _ | d
    · simp at hd
    · simp at hd; omega
    · have : s + 2 = 4 * 2 ^ d := by rw [hd]; ring
      omega

theorem solution :
    ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      3 ^ x + 4 ^ y = 5 ^ z → x = 2 ∧ y = 2 ∧ z = 2 := by
  intro x y z hx hy _ h
  obtain ⟨w, hw⟩ := jes345_z_even x y z hx h
  obtain ⟨u, hu⟩ := jes345_x_even x y z hy h
  have h5 : 5 ^ z = (5 ^ w) ^ 2 := by rw [hw, ← two_mul, pow_mul']
  have h4 : 4 ^ y = (2 ^ y) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hlt : 2 ^ y ≤ 5 ^ w := by
    have : (2 ^ y) ^ 2 ≤ (5 ^ w) ^ 2 := by rw [← h4, ← h5, ← h]; exact Nat.le_add_left _ _
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hlt
  have hfac : 3 ^ x = a * (a + 2 * 2 ^ y) := by
    rw [h4, h5, ha] at h; nlinarith
  have ha1 := jes345_factor_one x y a hfac
  subst ha1
  have h3u : 3 ^ x = (3 ^ u) ^ 2 := by rw [hu, ← two_mul, pow_mul']
  have hpos : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s, 3 ^ u = s + 1 := ⟨3 ^ u - 1, by omega⟩
  have hs2 : s * (s + 2) = 2 ^ (y + 1) := by
    rw [h3u, hs] at hfac; rw [pow_succ]; nlinarith
  have := jes345_two_pow s (y + 1) hs2
  subst this
  have hu1 : u = 1 := Nat.pow_right_injective (show 2 ≤ 3 by norm_num) (show 3 ^ u = 3 ^ 1 by simpa using hs)
  subst hu1
  have hy2 : y = 2 := by
    have : 2 ^ (y + 1) = 2 ^ 3 := by rw [← hs2]; norm_num
    have := Nat.pow_right_injective (le_refl 2) this
    omega
  subst hy2
  have hx2 : x = 2 := by omega
  subst hx2
  refine ⟨rfl, rfl, ?_⟩
  exact Nat.pow_right_injective (show 2 ≤ 5 by norm_num) (show 5 ^ z = 5 ^ 2 by rw [← h]; norm_num)
