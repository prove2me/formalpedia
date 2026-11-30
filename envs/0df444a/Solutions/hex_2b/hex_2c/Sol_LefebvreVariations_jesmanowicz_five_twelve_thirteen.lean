-- Prove2me | solution 1 for LefebvreVariations.jesmanowicz_five_twelve_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:40:04.967129+00:00
-- url     : https://prove2.me/submissions/981ee9f6-0890-4327-ae04-c915fff15c80

import Mathlib

theorem jes5_pow_mod_period (a m k n : ℕ) (h : a ^ k % m = 1) :
    a ^ n % m = a ^ (n % k) % m := by
  have hm : m ≠ 1 := by rintro rfl; have := Nat.mod_one (a ^ k); omega
  conv_lhs => rw [← Nat.div_add_mod n k, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, h]
  simp [Nat.one_mod_eq_one.mpr hm]

theorem jes5_pow_mod_zero (a m n : ℕ) (h : m ∣ a) (hn : 1 ≤ n) : a ^ n % m = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_pow h (by omega))

theorem solution :
    ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      5 ^ x + 12 ^ y = 13 ^ z → x = 2 ∧ y = 2 ∧ z = 2 := by
  intro x y z hx hy hz h
  -- mod 3: x even
  have h3 : (5 ^ x + 12 ^ y) % 3 = 13 ^ z % 3 := by rw [h]
  rw [Nat.add_mod, jes5_pow_mod_period 5 3 2 x (by norm_num),
    jes5_pow_mod_zero 12 3 y (by norm_num) hy,
    jes5_pow_mod_period 13 3 1 z (by norm_num)] at h3
  have hx2 : x % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one x with hr | hr
    · exact hr
    · rw [hr, Nat.mod_one] at h3; norm_num at h3
  -- mod 5
  have h5 : (5 ^ x + 12 ^ y) % 5 = 13 ^ z % 5 := by rw [h]
  rw [Nat.add_mod, jes5_pow_mod_zero 5 5 x (by norm_num) hx,
    jes5_pow_mod_period 12 5 4 y (by norm_num),
    jes5_pow_mod_period 13 5 4 z (by norm_num)] at h5
  have t5 : ∀ r < 4, ∀ s < 4, (0 + 12 ^ r % 5) % 5 = 13 ^ s % 5 → (r + 4 * 4 - 3 * s) % 4 = 0 := by
    decide
  have hyz5 := t5 (y % 4) (Nat.mod_lt _ (by norm_num)) (z % 4) (Nat.mod_lt _ (by norm_num)) h5
  -- mod 13
  have h13 : (5 ^ x + 12 ^ y) % 13 = 13 ^ z % 13 := by rw [h]
  rw [Nat.add_mod, jes5_pow_mod_period 5 13 4 x (by norm_num),
    jes5_pow_mod_period 12 13 2 y (by norm_num),
    jes5_pow_mod_zero 13 13 z (by norm_num) hz] at h13
  have t13 : ∀ r < 4, ∀ s < 2, (5 ^ r % 13 + 12 ^ s % 13) % 13 = 0 →
      (r = 2 ∧ s = 0) ∨ (r = 0 ∧ s = 1) := by
    decide
  have hxy13 := t13 (x % 4) (Nat.mod_lt _ (by norm_num)) (y % 2) (Nat.mod_lt _ (by norm_num)) h13
  -- mod 16
  have h16 : (5 ^ x + 12 ^ y) % 16 = 13 ^ z % 16 := by rw [h]
  rw [Nat.add_mod, jes5_pow_mod_period 5 16 4 x (by norm_num),
    jes5_pow_mod_period 13 16 4 z (by norm_num)] at h16
  have hy2 : 2 ≤ y := by
    by_contra hlt
    have hy1 : y = 1 := by omega
    subst hy1
    have hz4 : z % 4 = 3 := by omega
    have hx4 : x % 4 = 0 := by omega
    rw [hz4, hx4] at h16
    norm_num at h16
  have h16y : 12 ^ y % 16 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    have : 12 ^ y = 12 ^ 2 * 12 ^ (y - 2) := by rw [← pow_add]; congr 1; omega
    rw [this]
    exact Dvd.dvd.mul_right (by norm_num) _
  rw [h16y] at h16
  have t16 : ∀ r < 4, ∀ s < 4, (5 ^ r % 16 + 0) % 16 = 13 ^ s % 16 → r % 2 = 0 → s % 2 = 0 := by
    decide
  have hz2 := t16 (x % 4) (Nat.mod_lt _ (by norm_num)) (z % 4) (Nat.mod_lt _ (by norm_num)) h16
    (by omega)
  obtain ⟨v, rfl⟩ : ∃ v, y = 2 * v := ⟨y / 2, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by omega⟩
  rw [pow_mul', pow_mul'] at h
  set A := 13 ^ w with hA
  set B := 12 ^ v with hB
  have h5pos : 0 < 5 ^ x := by positivity
  have hBA : B < A := by
    have : B ^ 2 < A ^ 2 := by omega
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  obtain ⟨d, hd⟩ : ∃ d, A = B + d := ⟨A - B, by omega⟩
  have hprod : d * (2 * B + d) = 5 ^ x := by
    rw [hd] at h; nlinarith
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 (Dvd.intro _ hprod)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 (Dvd.intro_left _ hprod)
  have hBpos : 1 ≤ B := Nat.one_le_pow _ _ (by norm_num)
  have hd1 : d = 1 := by
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · simpa [hi0] using hi
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0] at hj; omega
    exfalso
    have h5d : 5 ∣ d := hi ▸ dvd_pow_self 5 (by omega)
    have h5e : 5 ∣ 2 * B + d := hj ▸ dvd_pow_self 5 (by omega)
    have h52B : 5 ∣ 2 * B := (Nat.dvd_add_left h5d).1 h5e
    rcases (Nat.Prime.dvd_mul Nat.prime_five).1 h52B with h | h
    · norm_num at h
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h
      norm_num at this
  rw [hd1] at hd
  have hv1 : v = 1 := by
    by_contra hne
    have hv2 : 2 ≤ v := by omega
    have hB16 : B % 16 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      have : B = 12 ^ 2 * 12 ^ (v - 2) := by rw [hB, ← pow_add]; congr 1; omega
      rw [this]
      exact Dvd.dvd.mul_right (by norm_num) _
    have hA16 : 13 ^ (w % 4) % 16 = 1 := by
      rw [← jes5_pow_mod_period 13 16 4 w (by norm_num), ← hA, hd]; omega
    have hw4 : w % 4 = 0 := by
      have t : ∀ s < 4, 13 ^ s % 16 = 1 → s = 0 := by decide
      exact t _ (Nat.mod_lt _ (by norm_num)) hA16
    have hA5 : A % 5 = 1 := by
      rw [hA, jes5_pow_mod_period 13 5 4 w (by norm_num), hw4]; norm_num
    have hB5 : 12 ^ (v % 4) % 5 = 0 := by
      rw [← jes5_pow_mod_period 12 5 4 v (by norm_num), ← hB]; omega
    have t : ∀ s < 4, 12 ^ s % 5 ≠ 0 := by decide
    exact t _ (Nat.mod_lt _ (by norm_num)) hB5
  subst hv1
  have hw : w = 1 := by
    have : 13 ^ w = 13 ^ 1 := by rw [← hA, hd, hB]; norm_num
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 13) this
  subst hw
  have hx' : 5 ^ x = 5 ^ 2 := by rw [hA, hB] at h; norm_num at h ⊢; omega
  exact ⟨Nat.pow_right_injective (by norm_num) hx', rfl, rfl⟩
