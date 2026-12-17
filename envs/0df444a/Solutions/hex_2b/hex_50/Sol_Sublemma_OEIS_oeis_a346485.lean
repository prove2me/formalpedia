-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a346485
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:03.591369+00:00
-- url     : https://prove2.me/submissions/428c0bd9-3ac8-4e46-8b86-5817b7bca932

import Mathlib
import Definitions.hex_65.hex_e5.Def_Sublemma_Rem_oeis_a346485

set_option autoImplicit false

open Problem

namespace OMA.P_oeis_a346485
open Problem Finset UniqueFactorizationMonoid

def C (m : ℕ) := if Squarefree m then m.totient else 0
def F (n : ℕ) := ∑ q ∈ n.primeFactors, C (ordCompl[q] n)
def G (n : ℕ) := ∑ q ∈ n.primeFactors, n.factorization q * rad (ordCompl[q] n)

lemma a342001_eq (n : ℕ) (hn : n ≠ 0) : a342001 n = (G n : ℚ) := by
  have h : a003557 n * rad n = n := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)
  have hk : a003557 n ≠ 0 := fun z => hn (by simpa [z] using h.symm)
  rw [a342001, div_eq_iff (by exact_mod_cast hk), ← Nat.cast_mul, Nat.cast_inj,
    Problem.deriv, G, sum_mul]
  refine sum_congr rfl fun q hq => ?_
  have hr : rad n = q * rad (ordCompl[q] n) := by
    unfold rad
    rw [← Nat.support_factorization (n := ordCompl[q] n), Nat.factorization_ordCompl,
      Finsupp.support_erase, Nat.support_factorization, mul_prod_erase _ (fun p => p) hq]
  have : n / q = a003557 n * rad (ordCompl[q] n) := by
    apply Nat.div_eq_of_eq_mul_left (Nat.pos_of_mem_primeFactors hq)
    calc n = a003557 n * rad n := h.symm
         _ = _ := by rw [hr]; ac_rfl
  rw [this]
  ac_rfl

lemma sum_C (m : ℕ) (hm : m ≠ 0) : ∑ d ∈ m.divisors, C d = rad m := by
  simp only [C, ← sum_filter, rad, ← Nat.radical_eq_prod_primeFactors]
  rw [← Nat.sum_totient (radical m)]
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨⟨h, _⟩, s⟩ => ⟨(dvd_radical_iff s.isRadical hm).2 h, radical_ne_zero⟩,
    fun ⟨h, _⟩ => ⟨⟨h.trans radical_dvd_self, hm⟩, squarefree_radical.squarefree_of_dvd h⟩⟩

lemma inner_sum (n q : ℕ) (hn : n ≠ 0) (hq : q.Prime) :
    ∑ d ∈ n.divisors with q ∣ d, C (ordCompl[q] d) =
      n.factorization q * ∑ d ∈ (ordCompl[q] n).divisors, C d := by
  let e := n.factorization q
  let m := ordCompl[q] n
  have hm : m ≠ 0 := (Nat.ordCompl_pos q hn).ne'
  have hqm : ¬q ∣ m := Nat.not_dvd_ordCompl hq hn
  have he : q ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have : e * ∑ d ∈ m.divisors, C d = ∑ x ∈ Icc 1 e ×ˢ m.divisors, C x.2 := by
    simp [sum_product, Nat.card_Icc]
  rw [this]
  apply sum_nbij' (fun d => (d.factorization q, ordCompl[q] d)) (fun x => q ^ x.1 * x.2)
  · intro d hd
    obtain ⟨hd, hqd⟩ := mem_filter.mp hd
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    have hd' := Nat.dvd_of_mem_divisors hd
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hq.factorization_pos_of_dvd hd0 hqd,
      (Nat.factorization_le_iff_dvd hd0 hn).2 hd' q⟩,
      Nat.mem_divisors.mpr ⟨Nat.ordCompl_dvd_ordCompl_of_dvd hd' q, hm⟩⟩
  · rintro ⟨j, d⟩ hx
    obtain ⟨⟨hj, hje⟩, hd, -⟩ := (show (1 ≤ j ∧ j ≤ e) ∧ d ∣ m ∧ m ≠ 0 by
      simpa only [mem_product, mem_Icc, Nat.mem_divisors] using hx)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ Nat.mul_dvd_mul (Nat.pow_dvd_pow q hje) hd,
      hn⟩, (dvd_pow_self q (by omega : j ≠ 0)).mul_right _⟩
  · exact fun d _ => Nat.ordProj_mul_ordCompl_eq_self d q
  · rintro ⟨j, d⟩ hx
    have hd := (mem_product.mp hx).2
    have hd0 := (Nat.pos_of_mem_divisors hd).ne'
    have hqd : ¬q ∣ d := fun h => hqm (h.trans (Nat.dvd_of_mem_divisors hd))
    simp [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hd0, hq.factorization_pow,
      Nat.factorization_eq_zero_of_not_dvd hqd, Nat.mul_div_cancel_left _ (pow_pos hq.pos _)]
  · exact fun _ _ => rfl

lemma sum_F (n : ℕ) (hn : n ≠ 0) : ∑ d ∈ n.divisors, F d = G n := by
  unfold F G
  rw [sum_comm' (t' := n.primeFactors) (s' := fun q => n.divisors.filter (q ∣ ·))]
  · exact sum_congr rfl fun q hq => by
      rw [inner_sum n q hn (Nat.prime_of_mem_primeFactors hq), sum_C _ (Nat.ordCompl_pos q hn).ne']
  · intro d q
    simp only [Nat.mem_divisors, mem_filter, Nat.mem_primeFactors]
    grind [dvd_trans, Nat.eq_zero_of_zero_dvd]

lemma a_eq (n : ℕ) (hn : 0 < n) : a n = (F n : ℚ) := by
  rw [← (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := fun k => (F k : ℚ))
    (g := a342001)).mp (fun k hk => by rw [a342001_eq _ hk.ne', ← sum_F _ hk.ne']; push_cast; rfl) n hn,
    a, Nat.sum_divisorsAntidiagonal' (f := fun x y => (ArithmeticFunction.moebius x : ℚ) * a342001 y)]

lemma C_zero (n q : ℕ) (hn : n ≠ 0) (hq : q.Prime) :
    C (ordCompl[q] n) = 0 ↔ ∃ p, p.Prime ∧ p ≠ q ∧ p ^ 2 ∣ n := by
  have hpos := Nat.totient_pos.mpr (Nat.ordCompl_pos q hn)
  simp [C, Nat.squarefree_iff_prime_squarefree, hpos.ne']
  constructor
  · rintro ⟨p, hp, hd⟩
    refine ⟨p, hp, ?_, by simpa [pow_two] using hd.trans (Nat.ordCompl_dvd n q)⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl hq hn ((dvd_mul_right p p).trans hd)
  · rintro ⟨p, hp, hpq, hd⟩
    refine ⟨p, hp, ?_⟩
    rw [← pow_two]
    exact Nat.dvd_ordCompl_of_dvd_not_dvd hd fun h =>
      hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm

lemma zero_iff (n : ℕ) (hn : 2 ≤ n) : F n = 0 ↔ n ∈ A036785 := by
  have hn0 : n ≠ 0 := by omega
  rw [F, sum_eq_zero_iff]
  simp only [A036785, Set.mem_ofPred_eq]
  constructor
  · intro h
    have H q (hq : q ∈ n.primeFactors) := (C_zero n q hn0 (Nat.prime_of_mem_primeFactors hq)).1 (h q hq)
    obtain ⟨p, hp, _, hd⟩ := H n.minFac (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn0⟩)
    obtain ⟨r, hr, hrp, hrd⟩ := H p (Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self p two_ne_zero).trans hd, hn0⟩)
    exact ⟨by omega, p, r, hp, hr, hrp.symm, hd, hrd⟩
  · rintro ⟨-, p, r, hp, hr, hpr, hd, hrd⟩ q hq
    rw [C_zero _ _ hn0 (Nat.prime_of_mem_primeFactors hq)]
    by_cases h : p = q
    · exact ⟨r, hr, h ▸ hpr.symm, hrd⟩
    · exact ⟨p, hp, h, hd⟩

end OMA.P_oeis_a346485

open OMA.P_oeis_a346485 Problem in
theorem solution :
    (a 1 = 0 ∧ ∀ n : ℕ, 2 ≤ n → (a n = 0 ↔ n ∈ A036785)) ∧ ∀ n : ℕ, 1 ≤ n → 0 ≤ a n := by
  refine ⟨⟨by simp [a_eq 1 one_pos, F], fun n hn => ?_⟩, fun n hn => ?_⟩
  · rw [a_eq n (by omega), Nat.cast_eq_zero, zero_iff n hn]
  · rw [a_eq n hn]
    positivity
