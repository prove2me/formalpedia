-- Prove2me | solution 2 for LefebvreVariations.jesmanowicz_three_four_five
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T22:04:30.470284+00:00
-- url     : https://prove2.me/submissions/b097046a-154a-4b5c-9a52-611c51976153

import Mathlib

lemma pow_two_of_dvd {A n : ℕ} (h : A ∣ 2 ^ n) : ∃ i, A = 2 ^ i := by
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h; exact ⟨i, hi⟩

lemma pow_three_of_dvd {A n : ℕ} (h : A ∣ 3 ^ n) : ∃ i, A = 3 ^ i := by
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h; exact ⟨i, hi⟩

lemma pow_mod4_zero (i : ℕ) (h : 2 ≤ i) : 2 ^ i % 4 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]; norm_num [Nat.mul_mod_left]

lemma even_z (x y z : ℕ) (hx : 1 ≤ x) (h : 3 ^ x + 4 ^ y = 5 ^ z) : Even z := by
  have h3 := congrArg (· % 3) h
  rw [Nat.add_mod, Nat.pow_mod 3, Nat.pow_mod 4, Nat.pow_mod 5] at h3
  norm_num [Nat.zero_pow (by omega : 0 < x)] at h3
  rcases Nat.even_or_odd z with he | ⟨k, rfl⟩
  · exact he
  · exfalso; rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at h3; norm_num at h3

lemma even_x (x y z : ℕ) (hy : 1 ≤ y) (h : 3 ^ x + 4 ^ y = 5 ^ z) : Even x := by
  have h4 := congrArg (· % 4) h
  rw [Nat.add_mod, Nat.pow_mod 4, Nat.pow_mod 5] at h4
  norm_num [Nat.zero_pow (by omega : 0 < y)] at h4
  rcases Nat.even_or_odd x with he | ⟨k, rfl⟩
  · exact he
  · exfalso; rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at h4; norm_num at h4

lemma key_i (a c i j : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hlt : 3 ^ a < 5 ^ c)
    (hi : 5 ^ c - 3 ^ a = 2 ^ i) (hj : 5 ^ c + 3 ^ a = 2 ^ j) : i = 1 := by
  obtain ⟨k, hk⟩ : Odd (3 ^ a) := Odd.pow (by decide)
  obtain ⟨l, hl⟩ : Odd (5 ^ c) := Odd.pow (by decide)
  have h5 : 5 ≤ 5 ^ c := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 5) hc
  have h3 : 3 ≤ 3 ^ a := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) ha
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with h0 | h1 | h2
  · exfalso; rw [h0, pow_zero] at hi; omega
  · exact h1
  · exfalso
    have hA := pow_mod4_zero i h2
    rw [← hi] at hA
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with j0 | j1 | j2
    · rw [j0] at hj; omega
    · rw [j1] at hj; omega
    · have hB := pow_mod4_zero j j2
      rw [← hj] at hB
      omega

theorem solution :
    ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      3 ^ x + 4 ^ y = 5 ^ z → x = 2 ∧ y = 2 ∧ z = 2 := by
  intro x y z hx hy hz h
  obtain ⟨c, rfl⟩ := even_z x y z hx h
  obtain ⟨a, rfl⟩ := even_x _ y _ hy h
  have ha : 1 ≤ a := by omega
  have hc : 1 ≤ c := by omega
  have hsq : (5 ^ c) ^ 2 = (3 ^ a) ^ 2 + 2 ^ (2 * y) := by
    rw [show (5 ^ c) ^ 2 = 5 ^ (c + c) by ring, show (3 ^ a) ^ 2 = 3 ^ (a + a) by ring,
      show 2 ^ (2 * y) = 4 ^ y by rw [pow_mul]; norm_num]
    omega
  have hlt : 3 ^ a < 5 ^ c := by
    by_contra hle; push_neg at hle
    have := Nat.pow_le_pow_left hle 2
    have : 0 < 2 ^ (2 * y) := by positivity
    omega
  have hAB : (5 ^ c - 3 ^ a) * (5 ^ c + 3 ^ a) = 2 ^ (2 * y) := by
    zify [hlt.le]; push_cast
    have : ((5 : ℤ) ^ c) ^ 2 = ((3 : ℤ) ^ a) ^ 2 + 2 ^ (2 * y) := by exact_mod_cast hsq
    nlinarith
  obtain ⟨i, hi⟩ := pow_two_of_dvd (Dvd.intro _ hAB)
  obtain ⟨j, hj⟩ := pow_two_of_dvd (Dvd.intro_left _ hAB)
  have hi1 := key_i a c i j ha hc hlt hi hj
  rw [hi1, pow_one] at hi
  -- 3^a + 1 = 4^(y-1)
  have hB : 5 ^ c + 3 ^ a = 2 ^ (2 * y - 1) := by
    have h2 : 2 * (5 ^ c + 3 ^ a) = 2 ^ (2 * y) := by rw [← hAB, hi]
    have h3 : 2 ^ (2 * y) = 2 * 2 ^ (2 * y - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  set P := 2 ^ (y - 1) with hP
  have hPP : 2 ^ (2 * y - 1) = 2 * (P * P) := by
    rw [hP, ← pow_add, ← pow_succ']; congr 1; omega
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hBP := hB.trans hPP
  have h3a : 3 ^ a = P * P - 1 := by
    clear_value P
    have e1 := hi; have e2 := hBP; have e3 := hlt
    clear * - e1 e2 e3
    generalize P * P = Q at e2 ⊢
    generalize 3 ^ a = u at e1 e2 e3 ⊢
    generalize 5 ^ c = v at e1 e2 e3 ⊢
    omega
  have hfac : (P - 1) * (P + 1) = 3 ^ a := by
    rw [h3a]; zify [hP1, (show 1 ≤ P * P by nlinarith)]; ring
  obtain ⟨s, hs⟩ := pow_three_of_dvd (Dvd.intro _ hfac)
  obtain ⟨r, hr⟩ := pow_three_of_dvd (Dvd.intro_left _ hfac)
  have hs0 : s = 0 := by
    by_contra hs0
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hr; omega
    have h1 : 3 ∣ 3 ^ r := dvd_pow_self 3 hr0
    have h2 : 3 ∣ 3 ^ s := dvd_pow_self 3 hs0
    omega
  rw [hs0, pow_zero] at hs
  have hP2 : P = 2 := by omega
  have hy2 : y = 2 := by
    have : 2 ^ (y - 1) = 2 ^ 1 := by rw [← hP, hP2]; norm_num
    have := Nat.pow_right_injective (le_refl 2) this
    omega
  have ha1 : 3 ^ a = 3 ^ 1 := by rw [h3a, hP2]; norm_num
  have ha1' := Nat.pow_right_injective (by norm_num : 2 ≤ 3) ha1
  have hc1 : 5 ^ c = 5 ^ 1 := by rw [ha1] at hi; omega
  have hc1' := Nat.pow_right_injective (by norm_num : 2 ≤ 5) hc1
  omega
