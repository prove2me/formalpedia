-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_deep_count_gap_two
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T18:51:29.257071+00:00
-- url     : https://prove2.me/submissions/23cb3e6f-82e6-4ed2-8b80-ec8eef7f205d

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

lemma rc_final3 (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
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

lemma rc_partition3 (m p : ℕ) (hmodd : Odd m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    A + B + C = p := by
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  have hfp : ∀ i ∈ Finset.range p, 1 ≤ f i := by
    intro i hi
    dsimp [f]
    exact pm_fact_ge_one (iterate_odd m i hmodd)
  have hA : A = ∑ i ∈ Finset.range p, if f i = 1 then (1 : ℕ) else 0 := by
    simpa [A] using (Finset.sum_boole (fun i => f i = 1) (Finset.range p)).symm
  have hB : B = ∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0 := by
    simpa [B] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).symm
  have hC : C = ∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0 := by
    simpa [C] using (Finset.sum_boole (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).symm
  change A + B + C = p
  rw [hA, hB, hC]
  calc
    (∑ i ∈ Finset.range p, if f i = 1 then (1 : ℕ) else 0) +
        (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) +
        (∑ i ∈ Finset.range p, if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0)
        = ∑ i ∈ Finset.range p, ((if f i = 1 then (1 : ℕ) else 0) +
            (if ¬ f i = 1 ∧ f i = 2 then (1 : ℕ) else 0) +
            (if ¬ f i = 1 ∧ ¬ f i = 2 then (1 : ℕ) else 0)) := by simp [Finset.sum_add_distrib]
    _ = ∑ i ∈ Finset.range p, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hfi := hfp i hi
            by_cases h1 : f i = 1 <;> by_cases h2 : f i = 2 <;> simp [h1, h2] <;> omega
    _ = p := by simp

lemma rc_A_gt_C (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    C < A := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  have hpart : A + B + C = p := by
    simpa [f, A, B, C] using (rc_partition3 m p hmodd)
  have hword : 3 ^ A * 9 ^ B * 5 ^ C ≤ 5 ^ A * 7 ^ B * 2 ^ C := by
    simpa [f, A, B, C] using (rc_final3 m p hm hmne hmodd hcyc hmin)
  have hApos : 0 < A := by
    by_contra hna
    have hA0 : A = 0 := Nat.eq_zero_of_not_pos hna
    have hword0 : 9 ^ B * 5 ^ C ≤ 7 ^ B * 2 ^ C := by
      simpa [hA0] using hword
    have hBCpos : 0 < B ∨ 0 < C := by
      have : B + C = p := by omega
      omega
    have h7le9 : 7 ^ B ≤ 9 ^ B := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 7) (by norm_num : (7:ℕ) ≤ 9) B
    have h2le5 : 2 ^ C ≤ 5 ^ C := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 2) (by norm_num : (2:ℕ) ≤ 5) C
    have hle : 7 ^ B * 2 ^ C ≤ 9 ^ B * 5 ^ C := Nat.mul_le_mul h7le9 h2le5
    have hstrict : 7 ^ B * 2 ^ C < 9 ^ B * 5 ^ C := by
      rcases hBCpos with hBp | hCp
      · calc
          7 ^ B * 2 ^ C < 9 ^ B * 2 ^ C := Nat.mul_lt_mul_of_pos_right
            (pow_lt_pow_left₀ (by norm_num : (7:ℕ) < 9) (by norm_num : (0:ℕ) ≤ 7) (by omega : B ≠ 0))
            (pow_pos (by norm_num : (0:ℕ) < 2) C)
          _ ≤ 9 ^ B * 5 ^ C := Nat.mul_le_mul_left (9 ^ B) h2le5
      · calc
          7 ^ B * 2 ^ C ≤ 9 ^ B * 2 ^ C := Nat.mul_le_mul_right (2 ^ C) h7le9
          _ < 9 ^ B * 5 ^ C := Nat.mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ (by norm_num : (2:ℕ) < 5) (by norm_num : (0:ℕ) ≤ 2) (by omega : C ≠ 0))
            (pow_pos (by norm_num : (0:ℕ) < 9) B)
    exact (not_lt_of_ge hword0 hstrict).elim
  by_contra hnot
  have hAC : A ≤ C := Nat.le_of_not_gt hnot
  let k := C - A
  have hCeq : C = A + k := by dsimp [k]; omega
  have hword2 : 3 ^ A * 9 ^ B * 5 ^ k ≤ 7 ^ B * 2 ^ A * 2 ^ k := by
    have hpos5 : 0 < 5 ^ A := pow_pos (by norm_num : (0 : ℕ) < 5) A
    have htmp : 5 ^ A * (3 ^ A * 9 ^ B * 5 ^ k) ≤ 5 ^ A * (7 ^ B * 2 ^ A * 2 ^ k) := by
      rw [hCeq] at hword
      simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using hword
    exact Nat.le_of_mul_le_mul_left htmp hpos5
  have h7pos : 0 < 7 ^ B := pow_pos (by norm_num : (0 : ℕ) < 7) B
  have h9ge7 : 7 ^ B ≤ 9 ^ B := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 7) (by norm_num : (7:ℕ) ≤ 9) B
  have hleft : 3 ^ A * 7 ^ B * 5 ^ k ≤ 3 ^ A * 9 ^ B * 5 ^ k := by
    simpa [mul_assoc] using Nat.mul_le_mul_left (3 ^ A) (Nat.mul_le_mul_right (5 ^ k) h9ge7)
  have hchain : 3 ^ A * 7 ^ B * 5 ^ k ≤ 7 ^ B * (2 ^ A * 2 ^ k) := le_trans hleft (by simpa [mul_assoc] using hword2)
  have hcancel : 3 ^ A * 5 ^ k ≤ 2 ^ A * 2 ^ k := by
    exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm, mul_left_comm, mul_assoc] using hchain) h7pos
  have h2lt3 : 2 ^ A < 3 ^ A :=
    pow_lt_pow_left₀ (by norm_num : (2:ℕ) < 3) (by norm_num : (0:ℕ) ≤ 2) (by omega : A ≠ 0)
  have h2le5 : 2 ^ k ≤ 5 ^ k := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 2) (by norm_num : (2:ℕ) ≤ 5) k
  have hstrict : 2 ^ A * 2 ^ k < 3 ^ A * 5 ^ k := by
    calc
      2 ^ A * 2 ^ k ≤ 2 ^ A * 5 ^ k := Nat.mul_le_mul_left (2 ^ A) h2le5
      _ < 3 ^ A * 5 ^ k := Nat.mul_lt_mul_of_pos_right h2lt3 (pow_pos (by norm_num : (0:ℕ) < 5) k)
  exact (not_lt_of_ge hcancel hstrict).elim

lemma rc_B_bound (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
    B ≤ 3 * A := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  have hword : 3 ^ A * 9 ^ B * 5 ^ C ≤ 5 ^ A * 7 ^ B * 2 ^ C := by
    simpa [f, A, B, C] using (rc_final3 m p hm hmne hmodd hcyc hmin)
  have hAgtC : C < A := by
    simpa [f, A, B, C] using (rc_A_gt_C m p hm hp hmne hmodd hcyc hmin)
  have hApos : 0 < A := by omega
  have h5ge2 : 2 ^ C ≤ 5 ^ C := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 2) (by norm_num : (2:ℕ) ≤ 5) C
  have hineq : 3 ^ A * 9 ^ B ≤ 5 ^ A * 7 ^ B := by
    have htmp : 3 ^ A * 9 ^ B * 2 ^ C ≤ 5 ^ A * 7 ^ B * 2 ^ C := by
      exact le_trans (Nat.mul_le_mul_left (3 ^ A * 9 ^ B) h5ge2) hword
    exact Nat.le_of_mul_le_mul_right htmp (pow_pos (by norm_num : (0 : ℕ) < 2) C)
  by_contra hnot
  have hBgt : 3 * A < B := Nat.lt_of_not_ge hnot
  let k := B - 3 * A
  have hBeq : B = 3 * A + k := by dsimp [k]; omega
  rw [hBeq] at hineq
  have htmp : 2187 ^ A * 9 ^ k ≤ 1715 ^ A * 7 ^ k := by
    rw [pow_add, pow_add] at hineq
    norm_num [pow_mul] at hineq
    calc
      2187 ^ A * 9 ^ k = 3 ^ A * (729 ^ A * 9 ^ k) := by
        rw [show (2187 : ℕ) = 3 * 729 by norm_num, mul_pow]
        ring
      _ ≤ 5 ^ A * (343 ^ A * 7 ^ k) := hineq
      _ = 1715 ^ A * 7 ^ k := by
        rw [show (1715 : ℕ) = 5 * 343 by norm_num, mul_pow]
        ring
  have hltpow : 1715 ^ A < 2187 ^ A :=
    pow_lt_pow_left₀ (by norm_num : (1715:ℕ) < 2187) (by norm_num : (0:ℕ) ≤ 1715) (by omega : A ≠ 0)
  have hlepow : 7 ^ k ≤ 9 ^ k := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 7) (by norm_num : (7:ℕ) ≤ 9) k
  have hstrict : 1715 ^ A * 7 ^ k < 2187 ^ A * 9 ^ k := by
    calc
      1715 ^ A * 7 ^ k ≤ 1715 ^ A * 9 ^ k := Nat.mul_le_mul_left (1715 ^ A) hlepow
      _ < 2187 ^ A * 9 ^ k := Nat.mul_lt_mul_of_pos_right hltpow (pow_pos (by norm_num : (0:ℕ) < 9) k)
  exact (not_lt_of_ge htmp hstrict).elim

lemma rc_five_two_lt_three : ∀ C : ℕ, 2 ≤ C → 5 * 2 ^ C < 3 ^ (C + 1)
  | 0, h => by omega
  | C + 1, h => by
      by_cases hC : 2 ≤ C
      · have ih := rc_five_two_lt_three C hC
        calc
          5 * 2 ^ (C + 1) = 2 * (5 * 2 ^ C) := by ring
          _ < 2 * 3 ^ (C + 1) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
          _ < 3 * 3 ^ (C + 1) := Nat.mul_lt_mul_of_pos_right (by norm_num : (2 : ℕ) < 3)
              (pow_pos (by norm_num : (0 : ℕ) < 3) (C + 1))
          _ = 3 ^ ((C + 1) + 1) := by rw [pow_succ]; ring
      · have hCeq : C = 1 := by omega
        subst C
        norm_num

theorem solution (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hA3 : 3 ≤
      (Finset.filter (fun i => (3 * syracuseStep^[i] m + 1).factorization 2 = 1)
        (Finset.range p)).card)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
    let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
    C + 2 ≤ A := by
  dsimp only
  let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
  let A := (Finset.filter (fun i => f i = 1) (Finset.range p)).card
  let B := (Finset.filter (fun i => ¬ f i = 1 ∧ f i = 2) (Finset.range p)).card
  let C := (Finset.filter (fun i => ¬ f i = 1 ∧ ¬ f i = 2) (Finset.range p)).card
  have hword : 3 ^ A * 9 ^ B * 5 ^ C ≤ 5 ^ A * 7 ^ B * 2 ^ C := by
    simpa [f, A, B, C] using (rc_final3 m p hm hmne hmodd hcyc hmin)
  have hCA : C < A := by
    simpa [f, A, B, C] using (rc_A_gt_C m p hm hp hmne hmodd hcyc hmin)
  have hA3' : 3 ≤ A := by simpa [f, A] using hA3
  have h7pos : 0 < 7 ^ B := pow_pos (by norm_num : (0 : ℕ) < 7) B
  have h7le9 : 7 ^ B ≤ 9 ^ B := pow_le_pow_left₀ (by norm_num : (0 : ℕ) ≤ 7) (by norm_num : (7:ℕ) ≤ 9) B
  have hleft : 3 ^ A * 7 ^ B * 5 ^ C ≤ 3 ^ A * 9 ^ B * 5 ^ C := by
    simpa [mul_assoc] using Nat.mul_le_mul_left (3 ^ A) (Nat.mul_le_mul_right (5 ^ C) h7le9)
  have hchain : 3 ^ A * 7 ^ B * 5 ^ C ≤ 5 ^ A * 7 ^ B * 2 ^ C := le_trans hleft hword
  have h5ineq : 3 ^ A * 5 ^ C ≤ 5 ^ A * 2 ^ C := by
    exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm, mul_left_comm, mul_assoc] using hchain) h7pos
  by_contra hnot
  have hAle : A ≤ C + 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hnot)
  have hAge : C + 1 ≤ A := Nat.succ_le_of_lt hCA
  have hAeq : A = C + 1 := Nat.le_antisymm hAle hAge
  have hCge2 : 2 ≤ C := by omega
  rw [hAeq] at h5ineq
  have hcancel : 3 ^ (C + 1) ≤ 5 * 2 ^ C := by
    have hpos : 0 < 5 ^ C := pow_pos (by norm_num : (0 : ℕ) < 5) C
    have htmp : 5 ^ C * 3 ^ (C + 1) ≤ 5 ^ C * (5 * 2 ^ C) := by
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h5ineq
    exact Nat.le_of_mul_le_mul_left htmp hpos
  have hlt := rc_five_two_lt_three C hCge2
  exact (not_lt_of_ge hcancel hlt).elim
