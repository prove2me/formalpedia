-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_extrema_mod_four
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T17:43:18.378975+00:00
-- url     : https://prove2.me/submissions/e1d33177-1068-4ccb-a6fa-ec5dd2d0edfc

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

lemma struct_mul (n : ℕ) :
    2 ^ (3 * n + 1).factorization 2 * syracuseStep n = 3 * n + 1 := by
  simpa [syracuseStep] using (ordProj_mul_ordCompl_eq_self (3 * n + 1) 2)

lemma struct_odd (n : ℕ) : ¬ 2 ∣ syracuseStep n := by
  simpa [syracuseStep] using (not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0))

lemma struct_odd_mod_four (x : ℕ) (h : Odd x) : x % 4 = 1 ∨ x % 4 = 3 := by
  rcases h with ⟨k, hk⟩
  omega

lemma struct_step_odd (n : ℕ) : Odd (syracuseStep n) := by
  exact (Nat.not_even_iff_odd).mp (by
    intro he
    rcases he with ⟨r, hr⟩
    apply struct_odd n
    use r
    omega)

lemma struct_mod_two (n : ℕ) : syracuseStep n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (syracuseStep n) with h | h
  · exact (struct_odd n (Nat.dvd_of_mod_eq_zero h)).elim
  · exact h

lemma struct_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma struct_pow_ge_four {v : ℕ} (hv : 2 ≤ v) : 4 ≤ 2 ^ v := by
  simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv : 2 ^ 2 ≤ 2 ^ v)

lemma struct_four_dvd {n : ℕ} (h : 2 ≤ (3 * n + 1).factorization 2) :
    4 ∣ 3 * n + 1 := by
  simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mpr h)

lemma struct_ascent (n : ℕ) (hnodd : Odd n) (hn1 : 1 < n) :
    n < syracuseStep n ↔ n % 4 = 3 := by
  have hmul := struct_mul n
  have hvpos := struct_fact_ge_one hnodd
  constructor
  · intro hup
    have hvle : (3 * n + 1).factorization 2 ≤ 1 := by
      by_contra hvnot
      have hvge : 2 ≤ (3 * n + 1).factorization 2 := by omega
      have h4lep := struct_pow_ge_four hvge
      have hsge : n + 1 ≤ syracuseStep n := by omega
      have hchain : 4 * (n + 1) ≤ 3 * n + 1 := by
        calc
          4 * (n + 1) ≤ 4 * syracuseStep n := Nat.mul_le_mul_left 4 hsge
          _ ≤ 2 ^ (3 * n + 1).factorization 2 * syracuseStep n :=
              Nat.mul_le_mul_right (syracuseStep n) h4lep
          _ = 3 * n + 1 := hmul
      omega
    have hveq : (3 * n + 1).factorization 2 = 1 := by omega
    have htwos : 2 * syracuseStep n = 3 * n + 1 := by simpa [hveq] using hmul
    have hsmod := struct_mod_two n
    omega
  · intro hmod
    let j := n / 4
    have hn_eq : n = 4 * j + 3 := by
      dsimp [j]
      omega
    have hthree : 3 * n + 1 = 2 * (6 * j + 5) := by omega
    have h6odd : ¬ 2 ∣ 6 * j + 5 := by omega
    have hnot4 : ¬ 4 ∣ 3 * n + 1 := by
      intro h4
      rw [hthree] at h4
      have h2 : 2 ∣ 6 * j + 5 := by
        apply Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2)
        simpa [show (4 : ℕ) = 2 * 2 by norm_num] using h4
      exact h6odd h2
    have hvle1 : (3 * n + 1).factorization 2 ≤ 1 := by
      by_contra hvnot
      have hvge : 2 ≤ (3 * n + 1).factorization 2 := by omega
      exact hnot4 (struct_four_dvd hvge)
    have hveq : (3 * n + 1).factorization 2 = 1 := by omega
    have hsval : syracuseStep n = 6 * j + 5 := by
      change (3 * n + 1) / 2 ^ (3 * n + 1).factorization 2 = 6 * j + 5
      rw [hveq, hthree]
      omega
    omega

lemma struct_descent (n : ℕ) (hnodd : Odd n) (hn1 : 1 < n) :
    syracuseStep n < n ↔ n % 4 = 1 := by
  have hmul := struct_mul n
  have hvpos := struct_fact_ge_one hnodd
  constructor
  · intro hdown
    have hvne1 : (3 * n + 1).factorization 2 ≠ 1 := by
      intro hv
      have htwos : 2 * syracuseStep n = 3 * n + 1 := by simpa [hv] using hmul
      omega
    have hvge2 : 2 ≤ (3 * n + 1).factorization 2 := by omega
    have hfour : 4 ∣ 3 * n + 1 := struct_four_dvd hvge2
    omega
  · intro hmod
    have hfour : 4 ∣ 3 * n + 1 := by omega
    have hvge2 : 2 ≤ (3 * n + 1).factorization 2 := by
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp
        (by simpa using hfour)
    have hge4 : 4 ≤ 2 ^ (3 * n + 1).factorization 2 := struct_pow_ge_four hvge2
    have hle : syracuseStep n ≤ (3 * n + 1) / 4 := by
      change (3 * n + 1) / 2 ^ (3 * n + 1).factorization 2 ≤ (3 * n + 1) / 4
      exact Nat.div_le_div_left hge4 (by norm_num : 0 < 4)
    omega

theorem solution (m p j : ℕ) (hm : 0 < m) (hp : 0 < p) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) (hmne : m ≠ 1)
    (hj : j < p) (hmax : ∀ i : ℕ, syracuseStep^[i] m ≤ syracuseStep^[j] m) :
    m % 4 = 3 ∧ (syracuseStep^[j] m) % 4 = 1 := by
  have hminlt : m < syracuseStep m := by
    have hge : m ≤ syracuseStep m := by simpa using hmin 1
    have hne : syracuseStep m ≠ m := by
      intro heq
      have hmul := struct_mul m
      rw [heq] at hmul
      have hvpos := struct_fact_ge_one hmodd
      by_cases hv1 : (3 * m + 1).factorization 2 = 1
      · have : 2 * m = 3 * m + 1 := by simpa [hv1] using hmul
        omega
      · have hvge2 : 2 ≤ (3 * m + 1).factorization 2 := by omega
        have h4lep := struct_pow_ge_four hvge2
        have hle : 4 * m ≤ 3 * m + 1 := by
          calc
            4 * m ≤ 2 ^ (3 * m + 1).factorization 2 * m := Nat.mul_le_mul_right m h4lep
            _ = 3 * m + 1 := hmul
        omega
    omega
  have hminmod : m % 4 = 3 := (struct_ascent m hmodd (by omega)).mp hminlt
  let M := syracuseStep^[j] m
  have hModd : Odd M := by
    cases j with
    | zero => simpa [M] using hmodd
    | succ k =>
        simpa [M, Function.iterate_succ_apply'] using (struct_step_odd (syracuseStep^[k] m))
  have hm_le_M : m ≤ M := by simpa [M] using hmin j
  have hMne : M ≠ 1 := by
    intro hM
    omega
  have hMgt : 1 < M := by omega
  have hnext : syracuseStep M ≤ M := by
    have hx := hmax (j + 1)
    simpa [M, Function.iterate_succ_apply'] using hx
  have hnotup : ¬ M < syracuseStep M := by omega
  have hMmod3 : M % 4 ≠ 3 := by
    intro h3
    exact hnotup ((struct_ascent M hModd hMgt).mpr h3)
  have hMmod : M % 4 = 1 := by
    have hdicho : M % 4 = 1 ∨ M % 4 = 3 := struct_odd_mod_four M hModd
    rcases hdicho with h1 | h3
    · exact h1
    · exact (hMmod3 h3).elim
  exact ⟨hminmod, hMmod⟩
