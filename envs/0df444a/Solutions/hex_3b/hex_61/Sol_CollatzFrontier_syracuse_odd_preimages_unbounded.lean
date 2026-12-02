-- Prove2me | solution 1 for CollatzFrontier.syracuse_odd_preimages_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T18:01:37.453991+00:00
-- url     : https://prove2.me/submissions/3e819cfe-e97d-4a53-9130-4cdcd5fc4a4e

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0


lemma pow_four_mod_three (k : ℕ) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [pow_succ]
      simpa [Nat.mul_mod, ih]

lemma four_pow_gt (B : ℕ) : B < 4 ^ B := by
  induction B with
  | zero => norm_num
  | succ B ih =>
      rw [pow_succ]
      have hp : 1 ≤ 4 ^ B := Nat.one_le_pow B 4 (by norm_num)
      omega

lemma two_pow_even (B : ℕ) : 2 ^ (2 * B) = 4 ^ B := by
  rw [pow_mul]
  norm_num

lemma two_pow_even4 (B : ℕ) : 2 ^ (2 * B + 4) = 16 * 4 ^ B := by
  rw [pow_add, two_pow_even]
  norm_num
  ring

lemma two_pow_odd5 (B : ℕ) : 2 ^ (2 * B + 5) = 32 * 4 ^ B := by
  rw [show 2 * B + 5 = (2 * B + 4) + 1 by omega, pow_succ, two_pow_even4]
  ring

-- helper: forward preimage construction (duplicated from preimage theorem)
lemma pre_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma pre_step_odd (n : ℕ) : Odd (syracuseStep n) := by
  have hnot : ¬ 2 ∣ syracuseStep n := by
    simpa [syracuseStep] using (not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0))
  exact (Nat.not_even_iff_odd).mp (by
    intro he
    rcases he with ⟨r, hr⟩
    apply hnot
    use r
    omega)

lemma pre_forward (m v : ℕ) (hmodd : Odd m) (hv : 0 < v) (hcong : (2 ^ v * m) % 3 = 1) :
    Odd ((2 ^ v * m - 1) / 3) ∧ syracuseStep ((2 ^ v * m - 1) / 3) = m := by
  have hmne : m ≠ 0 := by
    rcases hmodd with ⟨k, hk⟩
    omega
  have hvne : v ≠ 0 := by omega
  have hdiv : 3 ∣ 2 ^ v * m - 1 := by omega
  let n := (2 ^ v * m - 1) / 3
  have hmul3 : 3 * n = 2 ^ v * m - 1 := by
    dsimp [n]
    exact Nat.mul_div_cancel' hdiv
  have h3n : 3 * n + 1 = 2 ^ v * m := by omega
  have heven : 2 ∣ 2 ^ v * m :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 hvne : 2 ∣ 2 ^ v) m
  have hnodd : Odd n := by
    apply (Nat.not_even_iff_odd).mp
    intro he
    rcases he with ⟨r, hr⟩
    have h6 : 2 ∣ 3 * n := by
      use 3 * r
      omega
    have htwo : 2 ∣ 3 * n + 1 := by simpa [h3n] using heven
    omega
  refine ⟨hnodd, ?_⟩
  have hfac : (2 ^ v * m).factorization 2 = v := by
    rw [Nat.factorization_mul (pow_ne_zero v (by norm_num : (2 : ℕ) ≠ 0)) hmne]
    have hmfac0 : m.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h2m
      rcases hmodd with ⟨k, hk⟩
      omega
    simp [hmfac0, Nat.Prime.factorization_self Nat.prime_two]
  change (3 * n + 1) / 2 ^ (3 * n + 1).factorization 2 = m
  rw [h3n, hfac]
  exact Nat.mul_div_right m (pow_pos (by norm_num : (0 : ℕ) < 2) v)

lemma hcong_even (m B : ℕ) (h1 : m % 3 = 1) : (2 ^ (2 * B + 4) * m) % 3 = 1 := by
  rw [two_pow_even4]
  simp [Nat.mul_mod, pow_four_mod_three, h1]

lemma hcong_odd (m B : ℕ) (h2 : m % 3 = 2) : (2 ^ (2 * B + 5) * m) % 3 = 1 := by
  rw [two_pow_odd5]
  simp [Nat.mul_mod, pow_four_mod_three, h2]

theorem solution (m : ℕ) (hmodd : Odd m) (hm3 : m % 3 ≠ 0) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ Odd n ∧ syracuseStep n = m := by
  have hmpos : 0 < m := by
    rcases hmodd with ⟨k, hk⟩
    omega
  have hmge1 : 1 ≤ m := by omega
  have hcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · let v := 2 * B + 4
    have hv : 0 < v := by omega
    have hcong : (2 ^ v * m) % 3 = 1 := by
      dsimp [v]
      exact hcong_even m B h1
    let n := (2 ^ v * m - 1) / 3
    have h := pre_forward m v hmodd hv hcong
    refine ⟨n, ?_, h.1, h.2⟩
    have hmul3 : 3 * n = 2 ^ v * m - 1 := by
      dsimp [n]
      apply Nat.mul_div_cancel'
      omega
    have hpow : 16 * 4 ^ B ≤ 2 ^ v * m := by
      dsimp [v]
      rw [two_pow_even4]
      simpa using (Nat.mul_le_mul_left (16 * 4 ^ B) hmge1)
    have hg := four_pow_gt B
    omega
  · let v := 2 * B + 5
    have hv : 0 < v := by omega
    have hcong : (2 ^ v * m) % 3 = 1 := by
      dsimp [v]
      exact hcong_odd m B h2
    let n := (2 ^ v * m - 1) / 3
    have h := pre_forward m v hmodd hv hcong
    refine ⟨n, ?_, h.1, h.2⟩
    have hmul3 : 3 * n = 2 ^ v * m - 1 := by
      dsimp [n]
      apply Nat.mul_div_cancel'
      omega
    have hpow : 32 * 4 ^ B ≤ 2 ^ v * m := by
      dsimp [v]
      rw [two_pow_odd5]
      simpa using (Nat.mul_le_mul_left (32 * 4 ^ B) hmge1)
    have hg := four_pow_gt B
    omega

