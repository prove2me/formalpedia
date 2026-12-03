-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_valuation_word_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T18:41:22.492543+00:00
-- url     : https://prove2.me/submissions/3ecde7cf-3f95-4540-a951-22966a12b267

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0



lemma rc_ite_count (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) :
    (∏ i ∈ s, if p i then a else b) =
      a ^ (s.filter p).card * b ^ (s.filter (fun i => ¬ p i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      by_cases hp : p i
      · simp [Finset.filter_insert, hi, hp, ih, pow_succ]
        ring
      · simp [Finset.filter_insert, hi, hp, ih, pow_succ]
        ring

lemma pm_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma pm_mul (n : ℕ) : 2 ^ (3 * n + 1).factorization 2 * syracuseStep n = 3 * n + 1 := by
  simpa [syracuseStep] using (ordProj_mul_ordCompl_eq_self (3 * n + 1) 2)

lemma pm_step_odd (n : ℕ) : Odd (syracuseStep n) := by
  have hnot : ¬ 2 ∣ syracuseStep n := by
    simpa [syracuseStep] using (not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0))
  exact (Nat.not_even_iff_odd).mp (by
    intro he
    rcases he with ⟨r, hr⟩
    apply hnot
    use r
    omega)

lemma nondecreasing_valuation (x : ℕ) (hxodd : Odd x) (hx1 : 1 < x)
    (hle : syracuseStep x ≤ x) : 2 ≤ (3 * x + 1).factorization 2 := by
  have hvpos := pm_fact_ge_one hxodd
  by_contra hnot
  have hv1 : (3 * x + 1).factorization 2 = 1 := by omega
  have htwos : 2 * syracuseStep x = 3 * x + 1 := by simpa [hv1] using pm_mul x
  omega

lemma iterate_odd (m i : ℕ) (hmodd : Odd m) : Odd (syracuseStep^[i] m) := by
  induction i with
  | zero => simpa using hmodd
  | succ i ih => simpa [Function.iterate_succ_apply'] using (pm_step_odd (syracuseStep^[i] m))

lemma pred_of_min_valuation (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hpred : syracuseStep^[i] m = m) :
    2 ≤ (3 * syracuseStep^[i - 1] m + 1).factorization 2 := by
  have hmpos : 0 < m := by
    rcases hmodd with ⟨k, hk⟩
    omega
  have hxodd : Odd (syracuseStep^[i - 1] m) := iterate_odd m (i - 1) hmodd
  have hmx : m ≤ syracuseStep^[i - 1] m := hmin (i - 1)
  have hx1 : 1 < syracuseStep^[i - 1] m := by omega
  have hs : syracuseStep^[i] m = syracuseStep (syracuseStep^[i - 1] m) := by
    cases i with
    | zero => omega
    | succ k => simp [Function.iterate_succ_apply']
  have hT : syracuseStep (syracuseStep^[i - 1] m) = m := by
    simpa [hs] using hpred
  have hle : syracuseStep (syracuseStep^[i - 1] m) ≤ syracuseStep^[i - 1] m := by
    rw [hT]
    exact hmin (i - 1)
  exact nondecreasing_valuation (syracuseStep^[i - 1] m) hxodd hx1 hle

lemma pred_of_min_mod_four (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hpred : syracuseStep^[i] m = m) :
    (syracuseStep^[i - 1] m) % 4 = 1 := by
  let x := syracuseStep^[i - 1] m
  have hv : 2 ≤ (3 * x + 1).factorization 2 := by
    dsimp [x]
    exact pred_of_min_valuation m p i hmne hmodd hmin hi hpred
  have h4 : 4 ∣ 3 * x + 1 := by
    simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * x + 1 ≠ 0)).mpr hv)
  have hmod : (3 * x + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hxodd : Odd x := by
    dsimp [x]
    exact iterate_odd m (i - 1) hmodd
  rcases hxodd with ⟨k, hk⟩
  omega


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

lemma prod_mod3_aux (m p : ℕ) :
    (∏ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1)) % 3 = 1 := by
  induction p with
  | zero => norm_num
  | succ p ih =>
      rw [Finset.prod_range_succ]
      simp [Nat.mul_mod, ih]

lemma prod_mod_three (m p : ℕ) (hm : 0 < m) (hcyc : syracuseStep^[p] m = m) :
    (2 ^ (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) *
      (∏ i ∈ Finset.range p, syracuseStep^[i] m)) % 3 = 1 := by
  rw [← prod_cycle m p hm hcyc]
  exact prod_mod3_aux m p

lemma nodiv_cycle (m p : ℕ) (hm : 0 < m) (hcyc : syracuseStep^[p] m = m) :
    ∀ i ∈ Finset.range p, syracuseStep^[i] m % 3 ≠ 0 := by
  intro i hi hz
  have hmod := prod_mod_three m p hm hcyc
  have h3x : 3 ∣ syracuseStep^[i] m := Nat.dvd_of_mod_eq_zero hz
  have hdvdprod : syracuseStep^[i] m ∣ ∏ k ∈ Finset.range p, syracuseStep^[k] m := by
    exact Finset.dvd_prod_of_mem (fun k => syracuseStep^[k] m) hi
  have h3prod : 3 ∣ ∏ k ∈ Finset.range p, syracuseStep^[k] m := dvd_trans h3x hdvdprod
  have hzero : (2 ^ (∑ k ∈ Finset.range p, (3 * syracuseStep^[k] m + 1).factorization 2) *
      (∏ k ∈ Finset.range p, syracuseStep^[k] m)) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h3prod _)
  omega

lemma m8_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma m8_four_dvd {n : ℕ} (h : 2 ≤ (3 * n + 1).factorization 2) : 4 ∣ 3 * n + 1 := by
  simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mpr h)

lemma m8_eight_dvd {n : ℕ} (h : 3 ≤ (3 * n + 1).factorization 2) : 8 ∣ 3 * n + 1 := by
  simpa using ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mpr h)

lemma m8_mod_of_fact_ge_three {n : ℕ} (h : Odd n)
    (hv : 3 ≤ (3 * n + 1).factorization 2) : n % 8 = 5 := by
  have h8 := m8_eight_dvd hv
  have hmod : (3 * n + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  rcases h with ⟨k, hk⟩
  omega

lemma m8_fact_ge_three {n : ℕ} (hm : n % 8 = 5) :
    3 ≤ (3 * n + 1).factorization 2 := by
  have h8 : 8 ∣ 3 * n + 1 := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h8)

lemma m8_fact_eq_two {n : ℕ} (hm : n % 8 = 1) :
    (3 * n + 1).factorization 2 = 2 := by
  have h4 : 4 ∣ 3 * n + 1 := by omega
  have hvge : 2 ≤ (3 * n + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h4)
  have hnot8 : ¬ 8 ∣ 3 * n + 1 := by
    intro h8
    have hmod : (3 * n + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
    omega
  have hvle : (3 * n + 1).factorization 2 ≤ 2 := by
    by_contra hnot
    have hv3 : 3 ≤ (3 * n + 1).factorization 2 := by omega
    exact hnot8 (m8_eight_dvd hv3)
  omega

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

lemma m8_fact_two_iff (n : ℕ) (hnodd : Odd n) :
    (3 * n + 1).factorization 2 = 2 ↔ n % 8 = 1 := by
  constructor
  · intro hv
    have h4 : 4 ∣ 3 * n + 1 := m8_four_dvd (by omega)
    have hnot8 : ¬ 8 ∣ 3 * n + 1 := by
      intro h8
      have hv3 : 3 ≤ (3 * n + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp (by simpa using h8)
      omega
    have hmod4 : (3 * n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    have hmod8 : (3 * n + 1) % 8 ≠ 0 := by
      intro hz
      exact hnot8 (Nat.dvd_of_mod_eq_zero hz)
    rcases hnodd with ⟨k, hk⟩
    omega
  · exact m8_fact_eq_two

lemma m8_pow_ge_eight {v : ℕ} (hv : 3 ≤ v) : 8 ≤ 2 ^ v := by
  simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv : 2 ^ 3 ≤ 2 ^ v)



lemma rc_b1 (x : ℕ) (hodd : Odd x) (hf : (3 * x + 1).factorization 2 = 1) :
    3 * (3 * x + 1) ≤ 10 * x := by
  have h8 := (m8_fact_one_iff x hodd).mp hf
  rcases h8 with h | h <;> omega

lemma rc_bge2 (x : ℕ) (hodd : Odd x) (hx1 : x ≠ 1)
    (hf : 2 ≤ (3 * x + 1).factorization 2) : 5 * (3 * x + 1) ≤ 16 * x := by
  by_cases h2 : (3 * x + 1).factorization 2 = 2
  · have h8 := (m8_fact_two_iff x hodd).mp h2
    omega
  · have h3 : 3 ≤ (3 * x + 1).factorization 2 := by omega
    have h8 := m8_mod_of_fact_ge_three hodd h3
    omega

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


lemma rc_prod_three (s : Finset ℕ) (p1 p2 : ℕ → Prop) [DecidablePred p1] [DecidablePred p2]
    (a b c : ℕ) :
    (∏ i ∈ s, if p1 i then a else if p2 i then b else c) =
      a ^ (s.filter p1).card *
      b ^ (s.filter (fun i => ¬ p1 i ∧ p2 i)).card *
      c ^ (s.filter (fun i => ¬ p1 i ∧ ¬ p2 i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      by_cases h1 : p1 i
      · simp [Finset.filter_insert, hi, h1, ih, pow_succ]
        ring
      · by_cases h2 : p2 i
        · simp [Finset.filter_insert, hi, h1, h2, ih, pow_succ]
          ring
        · simp [Finset.filter_insert, hi, h1, h2, ih, pow_succ]
          ring

lemma rc_b2 (x : ℕ) (hodd : Odd x) (hx1 : x ≠ 1)
    (hf : (3 * x + 1).factorization 2 = 2) : 9 * (3 * x + 1) ≤ 28 * x := by
  have h8 := (m8_fact_two_iff x hodd).mp hf
  omega

lemma rc_b3 (x : ℕ) (hodd : Odd x) (hf : 3 ≤ (3 * x + 1).factorization 2) :
    5 * (3 * x + 1) ≤ 16 * x := by
  have h8 := m8_mod_of_fact_ge_three hodd hf
  omega

lemma rc_main3 (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    3 ^ A * 9 ^ B * 5 ^ C * 2 ^ (∑ i ∈ Finset.range p, f i) ≤
      10 ^ A * 28 ^ B * 16 ^ C := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  let K := ∑ i ∈ Finset.range p, f i
  have hpoint : ∀ i ∈ Finset.range p,
      (if f i = 1 then 3 else if f i = 2 then 9 else 5) *
          (3 * syracuseStep^[i] m + 1) ≤
        (if f i = 1 then 10 else if f i = 2 then 28 else 16) * syracuseStep^[i] m := by
    intro i hi
    have hodd := iterate_odd m i hmodd
    have hx1 : syracuseStep^[i] m ≠ 1 := by
      intro hx
      have hmi := hmin i
      omega
    have hfp : 1 ≤ f i := by
      dsimp [f]
      exact pm_fact_ge_one hodd
    by_cases hf1 : f i = 1
    · simp [hf1]
      dsimp [f] at hf1
      exact rc_b1 (syracuseStep^[i] m) hodd hf1
    · simp [hf1]
      by_cases hf2 : f i = 2
      · simp [hf2]
        dsimp [f] at hf2
        exact rc_b2 (syracuseStep^[i] m) hodd hx1 hf2
      · simp [hf2]
        have hf3 : 3 ≤ f i := by omega
        dsimp [f] at hf3
        exact rc_b3 (syracuseStep^[i] m) hodd hf3
  have hprod := Finset.prod_le_prod (fun i hi => Nat.zero_le _) hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  rw [prod_cycle m p hm hcyc] at hprod
  have hP : 0 < ∏ i ∈ Finset.range p, syracuseStep^[i] m := by
    apply Finset.prod_pos
    intro i hi
    exact rc_var_pos m i hm
  have hprod' : ((∏ i ∈ Finset.range p, if f i = 1 then (3 : ℕ) else if f i = 2 then 9 else 5) * 2 ^ K) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) ≤
      (∏ i ∈ Finset.range p, if f i = 1 then (10 : ℕ) else if f i = 2 then 28 else 16) *
        (∏ i ∈ Finset.range p, syracuseStep^[i] m) := by
    simpa [K, mul_assoc] using hprod
  have hcancel : (∏ i ∈ Finset.range p, if f i = 1 then (3 : ℕ) else if f i = 2 then 9 else 5) * 2 ^ K ≤
      (∏ i ∈ Finset.range p, if f i = 1 then (10 : ℕ) else if f i = 2 then 28 else 16) :=
    Nat.le_of_mul_le_mul_right hprod' hP
  have hd := rc_prod_three (Finset.range p) (fun i => f i = 1) (fun i => f i = 2) 3 9 5
  have hu := rc_prod_three (Finset.range p) (fun i => f i = 1) (fun i => f i = 2) 10 28 16
  rw [hd, hu] at hcancel
  simpa [A, B, C, K] using hcancel

theorem solution (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    3 ^ A * 9 ^ B * 5 ^ C ≤ 5 ^ A * 7 ^ B * 2 ^ C := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  let K := ∑ i ∈ Finset.range p, f i
  have hpoint2 : ∀ i ∈ Finset.range p,
      (if f i = 1 then 1 else if f i = 2 then 2 else 3) ≤ f i := by
    intro i hi
    have hodd := iterate_odd m i hmodd
    have hfp : 1 ≤ f i := by
      dsimp [f]
      exact pm_fact_ge_one hodd
    by_cases hf1 : f i = 1 <;> by_cases hf2 : f i = 2 <;> simp [hf1, hf2] <;> omega
  have hsum2 := Finset.sum_le_sum hpoint2
  have hsumg : (∑ i ∈ Finset.range p, (if f i = 1 then (1 : ℕ) else if f i = 2 then 2 else 3)) =
      p + B + 2 * C := by
    calc
      (∑ i ∈ Finset.range p, (if f i = 1 then (1 : ℕ) else if f i = 2 then 2 else 3))
          = ∑ i ∈ Finset.range p, (1 + (if ¬ f i = 1 ∧ f i = 2 then 1 else 0) +
              (if ¬ f i = 1 ∧ ¬ f i = 2 then 2 else 0)) := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases h1 : f i = 1 <;> by_cases h2 : f i = 2 <;> simp [h1, h2]
      _ = p + B + 2 * C := by
              have hb : (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) = B := by
                simpa [B] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p))
              have hc : (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (2 : ℕ) else 0) = 2 * C := by
                calc
                  (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (2 : ℕ) else 0)
                      = 2 * (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0) := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro i hi
                          by_cases hc : ¬ f i = 1 ∧ ¬ f i = 2 <;> simp [hc]
                  _ = 2 * C := by
                          rw [Finset.sum_boole (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)]
                          rfl
              simp [Finset.sum_add_distrib, B]
              rw [hc]
  have hK : p + B + 2 * C ≤ K := by
    rw [← hsumg]
    simpa [K] using hsum2
  have hpow : 2 ^ (p + B + 2 * C) ≤ 2 ^ K :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hK
  have hmain := rc_main3 m p hm hmne hmodd hcyc hmin
  have hmain' : 3 ^ A * 9 ^ B * 5 ^ C * 2 ^ K ≤ 10 ^ A * 28 ^ B * 16 ^ C := by
    simpa [f, A, B, C, K] using hmain
  have hstep : 3 ^ A * 9 ^ B * 5 ^ C * 2 ^ (p + B + 2 * C) ≤
      10 ^ A * 28 ^ B * 16 ^ C := le_trans (Nat.mul_le_mul_left _ hpow) hmain'
  have hABC : p + B + 2 * C = A + 2 * B + 3 * C := by
    have hpartition : A + B + C = p := by
      have hA : A = ∑ i ∈ Finset.range p, if f i = 1 then (1 : ℕ) else 0 := by
        simpa [A] using (Finset.sum_boole (fun i => f i = 1) (Finset.range p)).symm
      have hB : B = ∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0 := by
        simpa [B] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).symm
      have hC : C = ∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0 := by
        simpa [C] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).symm
      rw [hA, hB, hC]
      calc
        (∑ i ∈ Finset.range p, if f i = 1 then (1 : ℕ) else 0) +
            (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) +
            (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0)
            = ∑ i ∈ Finset.range p, ((if f i = 1 then (1 : ℕ) else 0) +
                (if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) +
                (if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0)) := by
                simp [Finset.sum_add_distrib]
        _ = ∑ i ∈ Finset.range p, (1 : ℕ) := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases h1 : f i = 1 <;> by_cases h2 : f i = 2 <;> simp [h1, h2]
        _ = p := by simp
    rw [← hpartition]
    ring
  rw [hABC] at hstep
  have hfacpos : 0 < 2 ^ A * 4 ^ B * 8 ^ C := by positivity
  have hrewrite : (2 ^ A * 4 ^ B * 8 ^ C) * (3 ^ A * 9 ^ B * 5 ^ C) ≤
      (2 ^ A * 4 ^ B * 8 ^ C) * (5 ^ A * 7 ^ B * 2 ^ C) := by
    calc
      (2 ^ A * 4 ^ B * 8 ^ C) * (3 ^ A * 9 ^ B * 5 ^ C)
          = 3 ^ A * 9 ^ B * 5 ^ C * 2 ^ (A + 2 * B + 3 * C) := by
              rw [pow_add, pow_add, pow_mul, pow_mul]
              norm_num
              ring
      _ ≤ 10 ^ A * 28 ^ B * 16 ^ C := hstep
      _ = (2 ^ A * 4 ^ B * 8 ^ C) * (5 ^ A * 7 ^ B * 2 ^ C) := by
              rw [show (10 : ℕ) = 2 * 5 by norm_num,
                  show (28 : ℕ) = 4 * 7 by norm_num,
                  show (16 : ℕ) = 8 * 2 by norm_num]
              rw [mul_pow, mul_pow, mul_pow]
              ring
  exact Nat.le_of_mul_le_mul_left hrewrite hfacpos
