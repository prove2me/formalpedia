-- Prove2me | solution 1 for Young.Hybrid.card_smooth_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:08.922293+00:00
-- url     : https://prove2.me/submissions/adc3e56e-b26b-42fe-9229-1519c287359d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Theorems.hex_6a.hex_31.Thm_Young_Hybrid_local_geom_le
import Theorems.hex_13.hex_40.Thm_Young_Hybrid_prod_primeFactors_pow_eq
import Theorems.hex_96.hex_26.Thm_Young_Hybrid_sum_divisors_rpowNeg
import Mathlib

/-!
# Multiplicity of the outer tuples (Theorem 1.5, stage C: (4.25))

For a fixed modulus `q₁`, the outer tuple `outer q₁ q₂` depends only on the `q₁`-smooth part of
`q₂` (`outer_eq_sp`). So the number of outer tuples met as `q₂` runs over `[1, Q]` is at most
the number of `q₁`-smooth `g ≤ Q`, which is `≪_ε (q₁ Q)^ε` by Rankin's trick
(`card_smooth_le`): `#{g ≤ Q} ≤ Q^ε Σ_{g | q₁^Q} g^{-ε} = Q^ε ∏_{p | q₁} Σ_e p^{-eε}`.
-/

open Finset Real

namespace Young.Hybrid

/-! ### Rankin's trick -/















/-! ### The outer tuple depends only on smooth parts -/



























end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- **Smooth numbers are rare**: `#{g ≤ Q : g is n-smooth} ≤ C (n Q)^ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n Q : ℕ, n ≠ 0 →
      (#((Icc 1 Q).filter fun g ↦ g.primeFactors ⊆ n.primeFactors) : ℝ) ≤
        C * (n : ℝ) ^ ε * (Q : ℝ) ^ ε := by
  set c : ℝ := 1 / (1 - (2 : ℝ) ^ (-ε)) with hc
  have h2 : (2 : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
  have h20 : 0 < (2 : ℝ) ^ (-ε) := by positivity
  have hc1 : 1 ≤ c := by
    rw [hc, le_div_iff₀ (by linarith)]; linarith
  set B : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ with hB
  refine ⟨c ^ (B + 1), one_le_pow₀ hc1, fun n Q hn ↦ ?_⟩
  set S := (Icc 1 Q).filter fun g ↦ g.primeFactors ⊆ n.primeFactors with hS
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have : S = ∅ := by rw [hS]; simp
    rw [this, card_empty, Nat.cast_zero]; positivity
  have hQ0 : Q ≠ 0 := hQ.ne'
  have hnQ : n ^ Q ≠ 0 := pow_ne_zero _ hn
  -- (a) Rankin
  have ha : (#S : ℝ) ≤ (Q : ℝ) ^ ε * ∑ g ∈ S, (g : ℝ) ^ (-ε) := by
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun g hg ↦ ?_
    rw [hS, mem_filter, mem_Icc] at hg
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg.1.1
    have hgQ : (g : ℝ) ≤ Q := by exact_mod_cast hg.1.2
    rw [Nat.cast_one, Real.rpow_neg hg0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      one_mul]
    exact Real.rpow_le_rpow hg0.le hgQ hε.le
  -- (b) every smooth `g ≤ Q` divides `n^Q`
  have hb : S ⊆ (n ^ Q).divisors := by
    intro g hg
    rw [hS, mem_filter, mem_Icc] at hg
    have hg0 : g ≠ 0 := by omega
    rw [Nat.mem_divisors]
    refine ⟨(Nat.factorization_le_iff_dvd hg0 hnQ).1 fun p ↦ ?_, hnQ⟩
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ g.primeFactors
    · have hpn := hg.2 hp
      have h1 : 1 ≤ n.factorization p := by
        rw [Nat.mem_primeFactors] at hpn
        exact (hpn.1.dvd_iff_one_le_factorization hn).1 hpn.2.1
      have h2 : g.factorization p ≤ Q := by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have := Nat.lt_pow_self (n := g.factorization p) hpp.one_lt
        have := Nat.ordProj_le p hg0
        omega
      nlinarith
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      rw [hp]; exact Nat.zero_le _
  have hc' : ∑ g ∈ S, (g : ℝ) ^ (-ε) ≤ ∑ d ∈ (n ^ Q).divisors, (d : ℝ) ^ (-ε) :=
    sum_le_sum_of_subset_of_nonneg hb fun _ _ _ ↦ by positivity
  rw [sum_divisors_rpowNeg hnQ, Nat.primeFactors_pow _ hQ0] at hc'
  -- (e) the local factors
  set f : ℕ → ℝ := fun p ↦ if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else c with hf
  have hf1 : ∀ p, 1 ≤ f p := fun p ↦ by simp only [hf]; split_ifs <;> linarith
  have he : ∏ p ∈ n.primeFactors, ∑ e ∈ range ((n ^ Q).factorization p + 1),
      ((p : ℝ) ^ (-ε)) ^ e ≤ ∏ p ∈ n.primeFactors, f p * ((p : ℝ) ^ n.factorization p) ^ ε := by
    refine prod_le_prod (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ n.factorization p := by
      rw [Nat.mem_primeFactors] at hp
      exact (hp.1.dvd_iff_one_le_factorization hn).1 hp.2.1
    exact local_geom_le hε hpp h1 _
  have hsmall : n.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε) ⊆ range (B + 1) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    push Not at hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have := rpow_le_rpow (by positivity) hp.2.le (show 0 ≤ 1 / ε by positivity)
    rwa [← rpow_mul hp0, mul_one_div_cancel hε.ne', rpow_one] at this
  have hprodf : ∏ p ∈ n.primeFactors, f p ≤ c ^ (B + 1) := by
    rw [← prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε)]
    have e1 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p = 1 :=
      prod_eq_one fun p hp ↦ by simp only [hf]; rw [if_pos (mem_filter.1 hp).2]
    have e2 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p =
        c ^ #(n.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε)) := by
      rw [← prod_const]
      exact prod_congr rfl fun p hp ↦ by simp only [hf]; rw [if_neg (mem_filter.1 hp).2]
    rw [e1, e2, one_mul]
    refine pow_le_pow_right₀ hc1 ?_
    exact (card_le_card hsmall).trans (by simp)
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    congr 1
    exact_mod_cast (prod_primeFactors_pow_eq hn).symm
  have hfin : ∏ p ∈ n.primeFactors, f p * ((p : ℝ) ^ n.factorization p) ^ ε ≤
      c ^ (B + 1) * (n : ℝ) ^ ε := by
    rw [prod_mul_distrib, hn']
    exact mul_le_mul_of_nonneg_right hprodf (prod_nonneg fun _ _ ↦ by positivity)
  calc (#S : ℝ) ≤ (Q : ℝ) ^ ε * ∑ g ∈ S, (g : ℝ) ^ (-ε) := ha
    _ ≤ (Q : ℝ) ^ ε * (c ^ (B + 1) * (n : ℝ) ^ ε) := by
        gcongr; exact hc'.trans (he.trans hfin)
    _ = c ^ (B + 1) * (n : ℝ) ^ ε * (Q : ℝ) ^ ε := by ring
