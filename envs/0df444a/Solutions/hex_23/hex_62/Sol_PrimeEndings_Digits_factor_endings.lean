-- Prove2me | solution 1 for PrimeEndings.Digits.factor_endings
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:45:18.826369+00:00
-- url     : https://prove2.me/submissions/d3d729f9-17ef-4263-bfe8-072779fa737a

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.DigitsLib

/-- A number coprime to 10 ends in 1, 3, 7 or 9. -/
lemma unit_digit {p : ℕ} (hp : Nat.Coprime p 10) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h : Nat.gcd (p % 10) 10 = 1 := by
    rw [← Nat.gcd_rec]; exact (Nat.coprime_comm.mp hp)
  have hlt : p % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases (p % 10) <;> simp_all

/-- The last digit of a product depends only on the last digits of the factors. -/
theorem ending_mul (p k : ℕ) : p * k % 10 = (p % 10) * (k % 10) % 10 := Nat.mul_mod p k 10

/-- Euler's theorem for 10 (`φ(10) = 4`): a number coprime to 10 has `p⁴` ending in 1. -/
theorem pow_four_ending {p : ℕ} (hp : Nat.Coprime p 10) : p ^ 4 % 10 = 1 := by
  rw [Nat.pow_mod]
  rcases unit_digit hp with h | h | h | h <;> rw [h]

/-- The last digit of `pᵏ` repeats with period 4, so it depends only on `k mod 4`. -/
theorem pow_ending_mod_four {p : ℕ} (hp : Nat.Coprime p 10) (k : ℕ) :
    p ^ k % 10 = p ^ (k % 4) % 10 := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
    pow_four_ending hp, one_pow]
  simp

/-- The forced last digit of the cofactor: if `p` is coprime to 10, the multiplier `k` in
`n = p * k` ends in `(n mod 10) * p³ mod 10`; multiplying by `p³` undoes multiplying by `p`. -/
theorem cofactor_ending {p : ℕ} (hp : Nat.Coprime p 10) (k : ℕ) :
    k % 10 = (p * k % 10) * p ^ 3 % 10 := by
  rw [Nat.mul_mod p k, Nat.mul_mod _ (p ^ 3), Nat.pow_mod, Nat.mod_mod]
  have hk : k % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rcases unit_digit hp with h | h | h | h <;> rw [h] <;> interval_cases (k % 10) <;> rfl

/-- Reverse of `unit_digit`: a number ending in 1, 3, 7 or 9 is coprime to 10. -/
lemma coprime_of_digit {n : ℕ} (h : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    Nat.Coprime n 10 := by
  rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
  rcases h with h | h | h | h <;> rw [h] <;> rfl

/-- A prime other than 2 and 5 is coprime to 10. -/
lemma prime_coprime_ten {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) : Nat.Coprime p 10 := by
  have : (10 : ℕ) = 2 * 5 := rfl
  rw [this]
  exact Nat.Coprime.mul_right ((Nat.coprime_primes hp Nat.prime_two).mpr h2)
    ((Nat.coprime_primes hp (by norm_num)).mpr h5)

/-- The last `j` digits of the cofactor are forced: if `p` is coprime to 10 and `p * m` and
`p * m'` agree in their last `j` digits, then so do `m` and `m'`. -/
theorem cofactor_last_digits {p : ℕ} (hp : Nat.Coprime p 10) (j : ℕ) {m m' : ℕ}
    (h : p * m ≡ p * m' [MOD 10 ^ j]) : m ≡ m' [MOD 10 ^ j] :=
  Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left j (Nat.coprime_comm.mp hp)) h

/-- Example from the notes: a multiple of 3 ending in 87 is `3 * m` with `m` ending in 29. -/
theorem three_times_ending_87 (m : ℕ) (h : 3 * m % 100 = 87) : m % 100 = 29 := by
  have := cofactor_last_digits (p := 3) (by norm_num) 2 (m := m) (m' := 29)
    (by unfold Nat.ModEq; norm_num [h])
  simpa [Nat.ModEq] using this

/-- The factor-pair endings of a number coprime to 10, for each last digit. -/
theorem factor_endings (a b : ℕ) (h : Nat.Coprime (a * b) 10) :
    ((a * b) % 10 = 1 → (a % 10 = 1 ∧ b % 10 = 1) ∨ (a % 10 = 3 ∧ b % 10 = 7) ∨
        (a % 10 = 7 ∧ b % 10 = 3) ∨ (a % 10 = 9 ∧ b % 10 = 9)) ∧
    ((a * b) % 10 = 3 → (a % 10 = 1 ∧ b % 10 = 3) ∨ (a % 10 = 3 ∧ b % 10 = 1) ∨
        (a % 10 = 7 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 7)) ∧
    ((a * b) % 10 = 7 → (a % 10 = 1 ∧ b % 10 = 7) ∨ (a % 10 = 7 ∧ b % 10 = 1) ∨
        (a % 10 = 3 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 3)) ∧
    ((a * b) % 10 = 9 → (a % 10 = 1 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 1) ∨
        (a % 10 = 3 ∧ b % 10 = 3) ∨ (a % 10 = 7 ∧ b % 10 = 7)) := by
  rw [Nat.mul_mod]
  rcases unit_digit (Nat.Coprime.coprime_mul_right h) with ha | ha | ha | ha <;>
  rcases unit_digit (Nat.Coprime.coprime_mul_left h) with hb | hb | hb | hb <;>
  rw [ha, hb] <;> norm_num

/-- A number ending in 3 or 7 is never a perfect square. -/
theorem not_square_of_ending (n : ℕ) (h : n % 10 = 3 ∨ n % 10 = 7) : ∀ m, m * m ≠ n := by
  intro m hm
  subst hm
  rw [Nat.mul_mod] at h
  have : m % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases (m % 10) <;> simp_all

/-- 3 and 7 are primitive roots mod 10: their powers reach every ending 1, 3, 7, 9. -/
theorem primitive_roots_ten (u : ℕ) (hu : Nat.Coprime u 10) :
    (∃ k < 4, 3 ^ k % 10 = u % 10) ∧ (∃ k < 4, 7 ^ k % 10 = u % 10) := by
  rcases unit_digit hu with h | h | h | h <;> rw [h]
  · exact ⟨⟨0, by norm_num, rfl⟩, ⟨0, by norm_num, rfl⟩⟩
  · exact ⟨⟨1, by norm_num, rfl⟩, ⟨3, by norm_num, rfl⟩⟩
  · exact ⟨⟨3, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩⟩
  · exact ⟨⟨2, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩⟩

/-- 1 and 9 are not primitive roots mod 10: their powers only end in 1 or 9. -/
theorem nine_pow_ending (k : ℕ) : 9 ^ k % 10 = 1 ∨ 9 ^ k % 10 = 9 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> simp

/-- The per-ending sieve. A number survives the sieve on the 40% exactly when it is above 5,
coprime to 10, and no prime `p` with `p² ≤ n` hits it with a multiplier `k` whose last digit
is the forced one, `k ≡ (n mod 10) · p³ (mod 10)`. So the sieve from `p`, restricted to the
numbers ending in one digit, only needs one multiplier class out of every ten. -/
theorem survives_iff_ending_sieve (n : ℕ) :
    Survives n ↔ 5 < n ∧ Nat.Coprime n 10 ∧
      ∀ p k, p.Prime → p * p ≤ n → k % 10 = (n % 10) * p ^ 3 % 10 → p * k ≠ n := by
  constructor
  · rintro ⟨h5, hd, hp⟩
    refine ⟨h5, coprime_of_digit hd, fun p k hpr hpp _ hpk => ?_⟩
    have hle : p ≤ n := le_trans (Nat.le_mul_self p) hpp
    exact hp p (by omega) hpp ⟨k, hpk.symm⟩ hpr
  · rintro ⟨h5, hc, hs⟩
    refine ⟨h5, unit_digit hc, fun p _ hpp hdvd hpr => ?_⟩
    obtain ⟨k, hk⟩ := hdvd
    have hpc : Nat.Coprime p 10 := Nat.Coprime.coprime_dvd_left ⟨k, hk⟩ hc
    exact hs p k hpr hpp (by rw [hk]; exact cofactor_ending hpc k) hk.symm

/-- The window sieve with forced multiplier digits: `n` is crossed out on `[a, b]` exactly
when it is crossed out by a multiplier carrying the forced last digit. -/
theorem crossedOut_iff_digit (a b n : ℕ) :
    CrossedOut a b n ↔ ∃ p k, p.Prime ∧ 3 ≤ p ∧ p ≠ 5 ∧ p * p ≤ b ∧ Nat.Coprime k 10 ∧
      max p ((a + p - 1) / p) ≤ k ∧ k ≤ b / p ∧ k % 10 = (n % 10) * p ^ 3 % 10 ∧ p * k = n := by
  constructor
  · rintro ⟨p, k, hp, h3, h5, hpb, hk, hlo, hhi, hpk⟩
    refine ⟨p, k, hp, h3, h5, hpb, hk, hlo, hhi, ?_, hpk⟩
    rw [← hpk]; exact cofactor_ending (prime_coprime_ten hp (by omega) h5) k
  · rintro ⟨p, k, hp, h3, h5, hpb, hk, hlo, hhi, -, hpk⟩
    exact ⟨p, k, hp, h3, h5, hpb, hk, hlo, hhi, hpk⟩

/-- Prime test by the per-ending sieve: a number above 5 is prime exactly when it is coprime to
10 and no prime `p` with `p² ≤ n` divides it through a multiplier with the forced last digit. -/
theorem prime_iff_ending_sieve (n : ℕ) :
    (n.Prime ∧ 5 < n) ↔ 5 < n ∧ Nat.Coprime n 10 ∧
      ∀ p k, p.Prime → p * p ≤ n → k % 10 = (n % 10) * p ^ 3 % 10 → p * k ≠ n := by
  constructor
  · rintro ⟨hn, h5⟩
    refine ⟨h5, ?_, fun p k hp hpp _ hpk => ?_⟩
    · exact prime_coprime_ten hn (by omega) (by omega)
    · subst hpk
      rcases Nat.prime_mul_iff.mp hn with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [mul_one] at hpp
        have h2 := hp.two_le
        nlinarith
      · exact Nat.not_prime_one hp
  · rintro ⟨h5, hc, hs⟩
    refine ⟨?_, h5⟩
    by_contra hnp
    have hn1 : n ≠ 1 := by omega
    set p := n.minFac with hpdef
    have hp : p.Prime := Nat.minFac_prime hn1
    have hpp : p * p ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp; rwa [sq] at this
    have hpk : p * (n / p) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hpc : Nat.Coprime p 10 := Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd n) hc
    refine hs p (n / p) hp hpp ?_ hpk
    conv_rhs => rw [← hpk]
    exact cofactor_ending hpc _

end PrimeEndings.DigitsLib

open PrimeEndings.DigitsLib in
theorem solution (a b : ℕ) (h : Nat.Coprime (a * b) 10) :
    ((a * b) % 10 = 1 → (a % 10 = 1 ∧ b % 10 = 1) ∨ (a % 10 = 3 ∧ b % 10 = 7) ∨
        (a % 10 = 7 ∧ b % 10 = 3) ∨ (a % 10 = 9 ∧ b % 10 = 9)) ∧
    ((a * b) % 10 = 3 → (a % 10 = 1 ∧ b % 10 = 3) ∨ (a % 10 = 3 ∧ b % 10 = 1) ∨
        (a % 10 = 7 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 7)) ∧
    ((a * b) % 10 = 7 → (a % 10 = 1 ∧ b % 10 = 7) ∨ (a % 10 = 7 ∧ b % 10 = 1) ∨
        (a % 10 = 3 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 3)) ∧
    ((a * b) % 10 = 9 → (a % 10 = 1 ∧ b % 10 = 9) ∨ (a % 10 = 9 ∧ b % 10 = 1) ∨
        (a % 10 = 3 ∧ b % 10 = 3) ∨ (a % 10 = 7 ∧ b % 10 = 7)) := by
  rw [Nat.mul_mod]
  rcases unit_digit (Nat.Coprime.coprime_mul_right h) with ha | ha | ha | ha <;>
  rcases unit_digit (Nat.Coprime.coprime_mul_left h) with hb | hb | hb | hb <;>
  rw [ha, hb] <;> norm_num
