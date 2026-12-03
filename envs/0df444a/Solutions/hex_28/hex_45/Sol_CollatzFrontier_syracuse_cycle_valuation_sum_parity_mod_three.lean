-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_valuation_sum_parity_mod_three
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T02:41:31.890303+00:00
-- url     : https://prove2.me/submissions/6308a44a-623c-443d-8f04-d5329935dff3

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0


lemma rc_min33 (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 33 ≤ m := by
  have hnot5 : m ≠ 5 := by
    intro hm5
    have hlt : syracuseStep^[1] m < m := by rw [hm5]; decide +kernel
    have hge := hmin 1
    omega
  have hnot3 : m ≠ 3 := by
    intro hm3
    have hlt : syracuseStep^[2] m < m := by rw [hm3]; decide +kernel
    have hge := hmin 2
    omega
  have hnot7 : m ≠ 7 := by
    intro hm7
    have hlt : syracuseStep^[5] m < m := by rw [hm7]; decide +kernel
    have hge := hmin 5
    omega
  have hnot9 : m ≠ 9 := by
    intro hm9
    have hlt : syracuseStep^[6] m < m := by rw [hm9]; decide +kernel
    have hge := hmin 6
    omega
  have hnot11 : m ≠ 11 := by
    intro hm11
    have hlt : syracuseStep^[4] m < m := by rw [hm11]; decide +kernel
    have hge := hmin 4
    omega
  have hnot13 : m ≠ 13 := by
    intro hm13
    have hlt : syracuseStep^[2] m < m := by rw [hm13]; decide +kernel
    have hge := hmin 2
    omega
  have hnot15 : m ≠ 15 := by
    intro hm15
    have hlt : syracuseStep^[5] m < m := by rw [hm15]; decide +kernel
    have hge := hmin 5
    omega
  have hnot17 : m ≠ 17 := by
    intro hm17
    have hlt : syracuseStep^[3] m < m := by rw [hm17]; decide +kernel
    have hge := hmin 3
    omega
  have hnot19 : m ≠ 19 := by
    intro hm19
    have hlt : syracuseStep^[6] m < m := by rw [hm19]; decide +kernel
    have hge := hmin 6
    omega
  have hnot21 : m ≠ 21 := by
    intro hm21
    have hlt : syracuseStep^[1] m < m := by rw [hm21]; decide +kernel
    have hge := hmin 1
    omega
  have hnot23 : m ≠ 23 := by
    intro hm23
    have hlt : syracuseStep^[4] m < m := by rw [hm23]; decide +kernel
    have hge := hmin 4
    omega
  have hnot25 : m ≠ 25 := by
    intro hm25
    have hlt : syracuseStep^[7] m < m := by rw [hm25]; decide +kernel
    have hge := hmin 7
    omega
  have hnot27 : m ≠ 27 := by
    intro hm27
    have hlt : syracuseStep^[41] m < m := by rw [hm27]; decide +kernel
    have hge := hmin 41
    omega
  have hnot29 : m ≠ 29 := by
    intro hm29
    have hlt : syracuseStep^[5] m < m := by rw [hm29]; decide +kernel
    have hge := hmin 5
    omega
  have hnot31 : m ≠ 31 := by
    intro hm31
    have hlt : syracuseStep^[39] m < m := by rw [hm31]; decide +kernel
    have hge := hmin 39
    omega
  rcases hmodd with ⟨k, hk⟩
  omega

lemma rc_min41Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 41 ≤ m := by
  have h33 : m ≠ 33 := by
    intro hm33
    have hlt : syracuseStep^[8] m < m := by rw [hm33]; decide +kernel
    have hge := hmin 8
    omega
  have h35 : m ≠ 35 := by
    intro hm35
    have hlt : syracuseStep^[3] m < m := by rw [hm35]; decide +kernel
    have hge := hmin 3
    omega
  have h37 : m ≠ 37 := by
    intro hm37
    have hlt : syracuseStep^[6] m < m := by rw [hm37]; decide +kernel
    have hge := hmin 6
    omega
  have h39 : m ≠ 39 := by
    intro hm39
    have hlt : syracuseStep^[11] m < m := by rw [hm39]; decide +kernel
    have hge := hmin 11
    omega
  have hbase : 33 ≤ m := rc_min33 m p hm hmne hmodd hmin
  rcases hmodd with ⟨k, hk⟩
  omega

lemma pm_mul (n : ℕ) : 2 ^ (3 * n + 1).factorization 2 * syracuseStep n = 3 * n + 1 := by
  simpa [syracuseStep] using (ordProj_mul_ordCompl_eq_self (3 * n + 1) 2)

lemma prod_general (m p : ℕ) :
    (∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) * m =
      2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) * syracuseStep^[p] m := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      rw [pow_add]
      rw [Function.iterate_succ_apply']
      calc
        ((∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) *
              (3 * syracuseStep^[p] m + 1)) * m
            = ((∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) *
                (2 ^ (3 * syracuseStep^[p] m + 1).factorization 2 *
                  syracuseStep (syracuseStep^[p] m))) * m := by
                    exact congrArg (fun t => ((∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) * t) * m)
                      (pm_mul (syracuseStep^[p] m)).symm
        _ = (2 ^ (3 * syracuseStep^[p] m + 1).factorization 2 *
                syracuseStep (syracuseStep^[p] m)) *
                ((∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) * m) := by ring
        _ = (2 ^ (3 * syracuseStep^[p] m + 1).factorization 2 *
                syracuseStep (syracuseStep^[p] m)) *
                (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
                  (∏ i ∈ Finset.range p, syracuseStep^[i] m) * syracuseStep^[p] m) := by rw [ih]
        _ = (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
                2 ^ (3 * syracuseStep^[p] m + 1).factorization 2) *
                ((∏ i ∈ Finset.range p, syracuseStep^[i] m) * syracuseStep^[p] m) *
                syracuseStep (syracuseStep^[p] m) := by ring
        _ = (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
                2 ^ (3 * syracuseStep^[p] m + 1).factorization 2) *
                (∏ i ∈ Finset.range (p + 1), syracuseStep^[i] m) *
                syracuseStep (syracuseStep^[p] m) := by
                    rw [Finset.prod_range_succ]

lemma prod_cycle (m p : ℕ) (hm : 0 < m) (hcyc : syracuseStep^[p] m = m) :
    (∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) =
      2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
  have h := prod_general m p
  rw [hcyc] at h
  exact Nat.eq_of_mul_eq_mul_right hm h

lemma rc_var_pos (m i : ℕ) (hm : 0 < m) : 0 < syracuseStep^[i] m := by
  induction i with
  | zero => simpa using hm
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hmul := pm_mul (syracuseStep^[i] m)
      by_contra hnot
      have hz : syracuseStep (syracuseStep^[i] m) = 0 := by omega
      rw [hz] at hmul
      omega

lemma rc_K41 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    2 ^ K * 41 ^ p ≤ 124 ^ p := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let K := ∑ i ∈ Finset.range p, f i
  have hm41 : 41 ≤ m := rc_min41Y m p hm hmne hmodd hmin
  have hpoint : ∀ i ∈ Finset.range p, 41 * (3 * syracuseStep^[i] m + 1) ≤
      124 * syracuseStep^[i] m := by
    intro i hi
    have hge := hmin i
    omega
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_range] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have htmp : (41 ^ p * 2 ^ K) * (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
      124 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [f, K, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hbase : 41 ^ p * 2 ^ K ≤ 124 ^ p := Nat.le_of_mul_le_mul_right htmp hP
  simpa [f, K, mul_comm] using hbase
lemma pm_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma m8_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma m8_four_dvd {n : ℕ} (h : 2 ≤ (3 * n + 1).factorization 2) : 4 ∣ 3 * n + 1 := by
  simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mpr h)

lemma m8_fact_eq_one {n : ℕ} (hm : n % 8 = 3 ∨ n % 8 = 7) :
    (3 * n + 1).factorization 2 = 1 := by
  have hodd : Odd n := by
    rcases hm with h | h
    · use (4 * (n / 8) + 1)
      omega
    · use (4 * (n / 8) + 3)
      omega
  have hvge := m8_fact_ge_one hodd
  have hnot4 : ¬ 4 ∣ 3 * n + 1 := by
    intro h4
    have hmod : (3 * n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    rcases hm with h | h <;> omega
  have hvle : (3 * n + 1).factorization 2 ≤ 1 := by
    by_contra hnot
    have hv2 : 2 ≤ (3 * n + 1).factorization 2 := by omega
    exact hnot4 (m8_four_dvd hv2)
  omega

lemma m8_fact_one_iff (n : ℕ) (hnodd : Odd n) :
    (3 * n + 1).factorization 2 = 1 ↔ (n % 8 = 3 ∨ n % 8 = 7) := by
  constructor
  · intro hv
    have hvge := m8_fact_ge_one hnodd
    have hnot4val : ¬ 2 ≤ (3 * n + 1).factorization 2 := by omega
    have hnot4 : ¬ 4 ∣ 3 * n + 1 := by
      intro h4
      have hv2 : 2 ≤ (3 * n + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h4)
      exact hnot4val hv2
    have hmod : (3 * n + 1) % 4 ≠ 0 := by
      intro hz
      exact hnot4 (Nat.dvd_of_mod_eq_zero hz)
    rcases hnodd with ⟨k, hk⟩
    omega
  · exact m8_fact_eq_one

lemma rc_K43 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    2 ^ K * 43 ^ p ≤ 130 ^ p := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let K := ∑ i ∈ Finset.range p, f i
  have hm43 : 43 ≤ m := by
    have hv1 : (3 * m + 1).factorization 2 = 1 := by
      have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
      have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
        intro hv2
        have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
          have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
          norm_num at hh ⊢
          exact hh
        have hmul := pm_mul m
        have hle : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
        have hge : m ≤ syracuseStep m := by simpa using hmin 1
        omega
      omega
    have hm8 := (m8_fact_one_iff m hmodd).1 hv1
    have hm41 : 41 ≤ m := rc_min41Y m p hm hmne hmodd hmin
    rcases hm8 with h3 | h7 <;> omega
  have hpoint : ∀ i ∈ Finset.range p, 43 * (3 * syracuseStep^[i] m + 1) ≤
      130 * syracuseStep^[i] m := by
    intro i hi
    have hge := hmin i
    omega
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_range] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have htmp : (43 ^ p * 2 ^ K) * (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
      130 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [f, K, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hbase : 43 ^ p * 2 ^ K ≤ 130 ^ p := Nat.le_of_mul_le_mul_right htmp hP
  simpa [f, K, mul_comm] using hbase

lemma rc_min43Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 43 ≤ m := by
  have hm41 : 41 ≤ m := rc_min41Y m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at h ⊢
        exact h
      have hmul := pm_mul m
      have hle : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega


lemma rc_K47 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    2 ^ K * 47 ^ p ≤ 142 ^ p := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let K := ∑ i ∈ Finset.range p, f i
  have hm47 : 47 ≤ m := by
    have h43 : m ≠ 43 := by
      intro hm43
      have hlt : syracuseStep^[9] m < m := by rw [hm43]; decide +kernel
      have hge := hmin 9
      omega
    have hm43v : 43 ≤ m := rc_min43Y m p hm hmne hmodd hmin
    have hv1 : (3 * m + 1).factorization 2 = 1 := by
      have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
      have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
        intro hv2
        have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
          have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
          norm_num at hh ⊢
          exact hh
        have hmul := pm_mul m
        have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
        have hge : m ≤ syracuseStep m := by simpa using hmin 1
        omega
      omega
    have hm8 := (m8_fact_one_iff m hmodd).1 hv1
    rcases hm8 with h3 | h7 <;> omega
  have hpoint : ∀ i ∈ Finset.range p, 47 * (3 * syracuseStep^[i] m + 1) ≤
      142 * syracuseStep^[i] m := by
    intro i hi
    have hge := hmin i
    omega
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_range] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have htmp : (47 ^ p * 2 ^ K) * (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
      142 ^ p * (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [f, K, mul_comm, mul_left_comm, mul_assoc] using hprod
  have hbase : 47 ^ p * 2 ^ K ≤ 142 ^ p := Nat.le_of_mul_le_mul_right htmp hP
  simpa [f, K, mul_comm] using hbase

lemma rc_min41X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 41 ≤ m := by
  have h33 : m ≠ 33 := by
    intro hm33
    have hlt : syracuseStep^[8] m < m := by rw [hm33]; decide +kernel
    have hge := hmin 8
    omega
  have h35 : m ≠ 35 := by
    intro hm35
    have hlt : syracuseStep^[3] m < m := by rw [hm35]; decide +kernel
    have hge := hmin 3
    omega
  have h37 : m ≠ 37 := by
    intro hm37
    have hlt : syracuseStep^[6] m < m := by rw [hm37]; decide +kernel
    have hge := hmin 6
    omega
  have h39 : m ≠ 39 := by
    intro hm39
    have hlt : syracuseStep^[11] m < m := by rw [hm39]; decide +kernel
    have hge := hmin 11
    omega
  have hbase : 33 ≤ m := rc_min33 m p hm hmne hmodd hmin
  rcases hmodd with ⟨k, hk⟩
  omega

lemma rc_min43X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 43 ≤ m := by
  have hm41 : 41 ≤ m := rc_min41X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at h ⊢
        exact h
      have hmul := pm_mul m
      have hle : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega

lemma rc_min47X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 47 ≤ m := by
  have h43 : m ≠ 43 := by
    intro hm43
    have hlt : syracuseStep^[9] m < m := by rw [hm43]; decide +kernel
    have hge := hmin 9
    omega
  have hbase : 43 ≤ m := rc_min43X m p hm hmne hmodd hmin
  have hmod4 : m % 4 = 3 := by
    have hv1 : (3 * m + 1).factorization 2 = 1 := by
      have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
      have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
        intro hv2
        have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
          have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
          norm_num at hh ⊢
          exact hh
        have hmul := pm_mul m
        have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
        have hge : m ≤ syracuseStep m := by simpa using hmin 1
        omega
      omega
    have hm8 := (m8_fact_one_iff m hmodd).1 hv1
    rcases hm8 with h3 | h7 <;> omega
  omega

lemma rc_min75X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 75 ≤ m := by
  have hnot47 : m ≠ 47 := by
    intro hmv
    have hlt : syracuseStep^[38] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 38
    omega
  have hnot51 : m ≠ 51 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 7
    omega
  have hnot55 : m ≠ 55 := by
    intro hmv
    have hlt : syracuseStep^[41] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 41
    omega
  have hnot59 : m ≠ 59 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 10
    omega
  have hnot63 : m ≠ 63 := by
    intro hmv
    have hlt : syracuseStep^[39] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 39
    omega
  have hnot67 : m ≠ 67 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 8
    omega
  have hnot71 : m ≠ 71 := by
    intro hmv
    have hlt : syracuseStep^[37] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 37
    omega
  have hbase : 47 ≤ m := rc_min47X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega

lemma rc_min123Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 123 ≤ m := by
  have hnot75 : m ≠ 75 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 3
    omega
  have hnot79 : m ≠ 79 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 11
    omega
  have hnot83 : m ≠ 83 := by
    intro hmv
    have hlt : syracuseStep^[40] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 40
    omega
  have hnot87 : m ≠ 87 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 9
    omega
  have hnot91 : m ≠ 91 := by
    intro hmv
    have hlt : syracuseStep^[33] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 33
    omega
  have hnot95 : m ≠ 95 := by
    intro hmv
    have hlt : syracuseStep^[38] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 38
    omega
  have hnot99 : m ≠ 99 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 7
    omega
  have hnot103 : m ≠ 103 := by
    intro hmv
    have hlt : syracuseStep^[31] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 31
    omega
  have hnot107 : m ≠ 107 := by
    intro hmv
    have hlt : syracuseStep^[36] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 36
    omega
  have hnot111 : m ≠ 111 := by
    intro hmv
    have hlt : syracuseStep^[24] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 24
    omega
  have hnot115 : m ≠ 115 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 10
    omega
  have hnot119 : m ≠ 119 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 10
    omega
  have hbase : 75 ≤ m := rc_min75X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega




lemma rc_min123X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 123 ≤ m := by
  have hnot75 : m ≠ 75 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 3
    omega
  have hnot79 : m ≠ 79 := by
    intro hmv
    have hlt : syracuseStep^[11] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 11
    omega
  have hnot83 : m ≠ 83 := by
    intro hmv
    have hlt : syracuseStep^[40] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 40
    omega
  have hnot87 : m ≠ 87 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 9
    omega
  have hnot91 : m ≠ 91 := by
    intro hmv
    have hlt : syracuseStep^[33] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 33
    omega
  have hnot95 : m ≠ 95 := by
    intro hmv
    have hlt : syracuseStep^[38] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 38
    omega
  have hnot99 : m ≠ 99 := by
    intro hmv
    have hlt : syracuseStep^[7] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 7
    omega
  have hnot103 : m ≠ 103 := by
    intro hmv
    have hlt : syracuseStep^[31] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 31
    omega
  have hnot107 : m ≠ 107 := by
    intro hmv
    have hlt : syracuseStep^[36] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 36
    omega
  have hnot111 : m ≠ 111 := by
    intro hmv
    have hlt : syracuseStep^[24] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 24
    omega
  have hnot115 : m ≠ 115 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 10
    omega
  have hnot119 : m ≠ 119 := by
    intro hmv
    have hlt : syracuseStep^[10] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 10
    omega
  have hbase : 75 ≤ m := rc_min75X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega



lemma rc_min171Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 171 ≤ m := by
  have hnot123 : m ≠ 123 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 15
    omega
  have hnot127 : m ≠ 127 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 15
    omega
  have hnot131 : m ≠ 131 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 8
    omega
  have hnot135 : m ≠ 135 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 13
    omega
  have hnot139 : m ≠ 139 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 13
    omega
  have hnot143 : m ≠ 143 := by
    intro hmv
    have hlt : syracuseStep^[37] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 37
    omega
  have hnot147 : m ≠ 147 := by
    intro hmv
    have hlt : syracuseStep^[42] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 42
    omega
  have hnot151 : m ≠ 151 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 3
    omega
  have hnot155 : m ≠ 155 := by
    intro hmv
    have hlt : syracuseStep^[30] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 30
    omega
  have hnot159 : m ≠ 159 := by
    intro hmv
    have hlt : syracuseStep^[18] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 18
    omega
  have hnot163 : m ≠ 163 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 6
    omega
  have hnot167 : m ≠ 167 := by
    intro hmv
    have hlt : syracuseStep^[23] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 23
    omega
  have hbase : 123 ≤ m := rc_min123X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega

lemma eq_pow_prodB (K p a B : ℕ) : (2 ^ K * B ^ p) ^ a = 2 ^ (a * K) * B ^ (a * p) := by
  rw [mul_pow]
  congr 1
  · rw [← pow_mul, show K * a = a * K by ring]
  · rw [← pow_mul, show p * a = a * p by ring]
lemma eq_pow_singleB (p a C : ℕ) : (C ^ p) ^ a = C ^ (a * p) := by
  rw [← pow_mul, show p * a = a * p by ring]
lemma eq_pow_singleB2 (a p C : ℕ) : (C ^ a) ^ p = C ^ (a * p) := by
  rw [← pow_mul]

theorem ratio_boundB (K p a b B C : ℕ) (hp : 0 < p) (hB : 0 < B) (hC : 0 < C)
    (hbase : 2 ^ K * B ^ p ≤ C ^ p)
    (hbig : C ^ a < 2 ^ b * B ^ a) : a * K ≤ b * p := by
  by_contra hnot
  have hle : b * p + 1 ≤ a * K := by omega
  have hpw0 : (C ^ a) ^ p < (2 ^ b * B ^ a) ^ p :=
    pow_lt_pow_left₀ hbig (by positivity) hp.ne'
  have hpw : C ^ (a * p) < 2 ^ (b * p) * B ^ (a * p) := by
    rw [mul_pow] at hpw0
    simpa [eq_pow_singleB2 a p C, ← pow_mul, show b * p = p * b by ring,
      show a * p = p * a by ring] using hpw0
  have h2le : 2 ^ (b * p + 1) ≤ 2 ^ (a * K) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hle
  have htwice : 2 * 2 ^ (b * p) ≤ 2 ^ (a * K) := by
    rw [pow_succ] at h2le
    nlinarith
  have h1 : 2 * C ^ (a * p) < 2 * (2 ^ (b * p) * B ^ (a * p)) := by nlinarith
  have hposB : 0 < B ^ (a * p) := pow_pos hB _
  have hle2 : 2 * (2 ^ (b * p) * B ^ (a * p)) ≤ 2 ^ (a * K) * B ^ (a * p) := by
    nlinarith
  have hcontra : 2 * C ^ (a * p) < 2 ^ (a * K) * B ^ (a * p) :=
    lt_of_lt_of_le h1 hle2
  have hbaseA : 2 ^ (a * K) * B ^ (a * p) ≤ C ^ (a * p) := by
    rw [← eq_pow_prodB K p a B, ← eq_pow_singleB p a C]
    exact pow_le_pow_left₀ (by positivity) hbase a
  have hposC : 0 < C ^ (a * p) := pow_pos hC _
  nlinarith


lemma rc_min171X (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 171 ≤ m := by
  have hnot123 : m ≠ 123 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 15
    omega
  have hnot127 : m ≠ 127 := by
    intro hmv
    have hlt : syracuseStep^[15] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 15
    omega
  have hnot131 : m ≠ 131 := by
    intro hmv
    have hlt : syracuseStep^[8] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 8
    omega
  have hnot135 : m ≠ 135 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 13
    omega
  have hnot139 : m ≠ 139 := by
    intro hmv
    have hlt : syracuseStep^[13] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 13
    omega
  have hnot143 : m ≠ 143 := by
    intro hmv
    have hlt : syracuseStep^[37] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 37
    omega
  have hnot147 : m ≠ 147 := by
    intro hmv
    have hlt : syracuseStep^[42] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 42
    omega
  have hnot151 : m ≠ 151 := by
    intro hmv
    have hlt : syracuseStep^[3] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 3
    omega
  have hnot155 : m ≠ 155 := by
    intro hmv
    have hlt : syracuseStep^[30] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 30
    omega
  have hnot159 : m ≠ 159 := by
    intro hmv
    have hlt : syracuseStep^[18] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 18
    omega
  have hnot163 : m ≠ 163 := by
    intro hmv
    have hlt : syracuseStep^[6] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 6
    omega
  have hnot167 : m ≠ 167 := by
    intro hmv
    have hlt : syracuseStep^[23] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 23
    omega
  have hbase : 123 ≤ m := rc_min123X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega

lemma rc_min219Y (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 219 ≤ m := by
  have hnot171 : m ≠ 171 := by
    intro hmv
    have hlt : syracuseStep^[45] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 45
    omega
  have hnot175 : m ≠ 175 := by
    intro hmv
    have hlt : syracuseStep^[28] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 28
    omega
  have hnot179 : m ≠ 179 := by
    intro hmv
    have hlt : syracuseStep^[9] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 9
    omega
  have hnot183 : m ≠ 183 := by
    intro hmv
    have hlt : syracuseStep^[33] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 33
    omega
  have hnot187 : m ≠ 187 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 14
    omega
  have hnot191 : m ≠ 191 := by
    intro hmv
    have hlt : syracuseStep^[14] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 14
    omega
  have hnot195 : m ≠ 195 := by
    intro hmv
    have hlt : syracuseStep^[43] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 43
    omega
  have hnot199 : m ≠ 199 := by
    intro hmv
    have hlt : syracuseStep^[43] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 43
    omega
  have hnot203 : m ≠ 203 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 12
    omega
  have hnot207 : m ≠ 207 := by
    intro hmv
    have hlt : syracuseStep^[31] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 31
    omega
  have hnot211 : m ≠ 211 := by
    intro hmv
    have hlt : syracuseStep^[12] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 12
    omega
  have hnot215 : m ≠ 215 := by
    intro hmv
    have hlt : syracuseStep^[36] m < m := by rw [hmv]; decide +kernel
    have hge := hmin 36
    omega
  have hbase : 171 ≤ m := rc_min171X m p hm hmne hmodd hmin
  have hv1 : (3 * m + 1).factorization 2 = 1 := by
    have hvge : 1 ≤ (3 * m + 1).factorization 2 := pm_fact_ge_one hmodd
    have hvnot : ¬ 2 ≤ (3 * m + 1).factorization 2 := by
      intro hv2
      have hpow : 4 ≤ 2 ^ (3 * m + 1).factorization 2 := by
        have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
        norm_num at hh ⊢
        exact hh
      have hmul := pm_mul m
      have hle4 : 4 * syracuseStep m ≤ 3 * m + 1 := by nlinarith
      have hge : m ≤ syracuseStep m := by simpa using hmin 1
      omega
    omega
  have hm8 := (m8_fact_one_iff m hmodd).1 hv1
  rcases hm8 with h3 | h7 <;> omega



lemma even_succ_not (v : ℕ) (he : Even v) : ¬ Even (v+1) := by
  rcases he with ⟨k, hk⟩
  subst v
  intro h
  rcases h with ⟨l, hl⟩
  omega
lemma odd_succ_even (v : ℕ) (he : ¬ Even v) : Even (v+1) := by
  have ho : Odd v := Nat.not_even_iff_odd.mp he
  rcases ho with ⟨k, hk⟩
  subst v
  exact ⟨k+1, by omega⟩
lemma pow2_mod3 (v : ℕ) : 2 ^ v % 3 = if Even v then 1 else 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases he : Even v
      · have hn := even_succ_not v he
        simp [he, hn]
      · have hn := odd_succ_even v he
        simp [he, hn]
lemma rc_mod3parity (n m v : ℕ) (h : 2 ^ v * m = 3 * n + 1) :
    m % 3 ≠ 0 ∧ (Even v ↔ m % 3 = 1) := by
  have hmod : (2 ^ v * m) % 3 = 1 := by rw [h]; omega
  rw [Nat.mul_mod, pow2_mod3] at hmod
  by_cases he : Even v
  · simp [he] at hmod
    exact ⟨by omega, ⟨fun _ => hmod, fun _ => he⟩⟩
  · simp [he] at hmod
    have hm2 : m % 3 = 2 := by
      clear h he
      omega
    refine ⟨by rw [hm2]; norm_num, ?_⟩
    constructor
    · intro hhEven
      exact False.elim (he hhEven)
    · intro hhmod
      rw [hm2] at hhmod
      norm_num at hhmod

lemma rc_step_not_div_three (n : ℕ) : syracuseStep n % 3 ≠ 0 := by
  exact (rc_mod3parity n (syracuseStep n) ((3 * n + 1).factorization 2) (pm_mul n)).1

lemma rc_no3 (m p i : ℕ) (hp : 0 < p) (hcyc : syracuseStep^[p] m = m) :
    syracuseStep^[i] m % 3 ≠ 0 := by
  cases i with
  | zero =>
      rw [← hcyc]
      cases p with
      | zero => omega
      | succ q =>
          rw [Function.iterate_succ_apply']
          exact rc_step_not_div_three (syracuseStep^[q] m)
  | succ j =>
      rw [Function.iterate_succ_apply']
      exact rc_step_not_div_three (syracuseStep^[j] m)


lemma pm_step_odd (n : ℕ) : Odd (syracuseStep n) := by
  have hnot : ¬ 2 ∣ syracuseStep n := by
    simpa [syracuseStep] using (not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0))
  exact (Nat.not_even_iff_odd).mp (by
    intro he
    rcases he with ⟨r, hr⟩
    apply hnot
    use r
    omega)

lemma iterate_odd (m i : ℕ) (hmodd : Odd m) : Odd (syracuseStep^[i] m) := by
  induction i with
  | zero => simpa using hmodd
  | succ i ih => simpa [Function.iterate_succ_apply'] using (pm_step_odd (syracuseStep^[i] m))


lemma sum_mod_two_card_odd (s : Finset ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ s, f i) % 2 = (s.filter (fun i => Odd (f i))).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      by_cases hodd : Odd (f i)
      · have hnotmem : i ∉ s.filter (fun j => Odd (f j)) := by simp [hi]
        rw [Finset.sum_insert hi, Finset.filter_insert, if_pos hodd,
            Finset.card_insert_of_notMem hnotmem]
        rcases hodd with ⟨k, hk⟩
        omega
      · have hnotmem : i ∉ s.filter (fun j => Odd (f j)) := by simp [hodd, hi]
        rw [Finset.sum_insert hi, Finset.filter_insert, if_neg hodd]
        rcases (Nat.not_odd_iff_even).1 hodd with ⟨k, hk⟩
        omega


theorem solution (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    (∑ i ∈ Finset.range p, f i) % 2 =
      (Finset.filter (fun i => syracuseStep^[i + 1] m % 3 = 2) (Finset.range p)).card % 2 := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  have hsumodd := sum_mod_two_card_odd (Finset.range p) f
  have hset : (Finset.filter (fun i => Odd (f i)) (Finset.range p)) =
      (Finset.filter (fun i => syracuseStep^[i + 1] m % 3 = 2) (Finset.range p)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hi
      have hoddstate : Odd (syracuseStep^[i] m) := iterate_odd m i hmodd
      have hmul := pm_mul (syracuseStep^[i] m)
      have hpar := rc_mod3parity (syracuseStep^[i] m) (syracuseStep^[i + 1] m) (f i) (by
        simpa [f, Function.iterate_succ_apply'] using hmul)
      have hneven : ¬ Even (f i) := by
        rcases hi.2 with ⟨k, hk⟩
        intro he
        rcases he with ⟨l, hl⟩
        omega
      have hx1 : syracuseStep^[i + 1] m % 3 ≠ 1 := by
        intro hx
        exact hneven ((hpar.2).2 hx)
      have hxlt : syracuseStep^[i + 1] m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      omega
    · intro hi
      have hoddstate : Odd (syracuseStep^[i] m) := iterate_odd m i hmodd
      have hmul := pm_mul (syracuseStep^[i] m)
      have hpar := rc_mod3parity (syracuseStep^[i] m) (syracuseStep^[i + 1] m) (f i) (by
        simpa [f, Function.iterate_succ_apply'] using hmul)
      have hneven : ¬ Even (f i) := by
        intro he
        have hx := (hpar.2).1 he
        omega
      exact ⟨hi.1, (Nat.not_even_iff_odd).mp hneven⟩
  rw [hset] at hsumodd
  exact hsumodd
