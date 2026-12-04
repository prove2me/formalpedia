-- Prove2me | solution 1 for SubexpPrimes.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:26:39.703085+00:00
-- url     : https://prove2.me/submissions/67a28039-6e65-4403-bb7f-012e6120038b

import Mathlib


open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open Finset

namespace SubexpPrimes_L41

noncomputable def S (d : ℕ) : ℝ :=
  ∑ c ∈ (Icc 1 d).filter (fun c => Nat.Coprime c d), Real.cos (2 * Real.pi * c / d)

lemma sum_S (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, S d = ∑ c ∈ Icc 1 n, Real.cos (2 * Real.pi * c / n) := by
  unfold S
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => x.2 * (n / x.1))
    (fun c _ => ⟨n / Nat.gcd c n, c / Nat.gcd c n⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, c⟩ hx
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_Icc] at hx ⊢
    obtain ⟨⟨hdn, -⟩, ⟨h1, h2⟩, -⟩ := hx
    have hq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_dvd_of_pos hdn hn)
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hq.ne'), ?_⟩
    calc c * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ h2
      _ = n := Nat.mul_div_cancel' hdn
  · intro c hc
    simp only [mem_Icc] at hc
    have hg : 0 < Nat.gcd c n := Nat.gcd_pos_of_pos_right _ hn
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_Icc]
    refine ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right c n), hn.ne'⟩, ⟨?_, ?_⟩,
      Nat.coprime_div_gcd_div_gcd hg⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left c n)) hg
    · exact Nat.div_le_div_right hc.2
  · rintro ⟨d, c⟩ hx
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_Icc] at hx
    obtain ⟨⟨hdn, -⟩, ⟨h1, h2⟩, hcop⟩ := hx
    have hq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_dvd_of_pos hdn hn)
    have hg : Nat.gcd (c * (n / d)) n = n / d := by
      calc Nat.gcd (c * (n / d)) n = Nat.gcd (c * (n / d)) (d * (n / d)) := by
            rw [Nat.mul_div_cancel' hdn]
        _ = Nat.gcd c d * (n / d) := Nat.gcd_mul_right _ _ _
        _ = n / d := by rw [hcop, one_mul]
    simp only [hg, Nat.div_div_self hdn hn.ne', Nat.mul_div_cancel _ hq]
  · intro c hc
    simp only [mem_Icc] at hc
    have hg : 0 < Nat.gcd c n := Nat.gcd_pos_of_pos_right _ hn
    simp only [Nat.div_div_self (Nat.gcd_dvd_right c n) hn.ne',
      Nat.div_mul_cancel (Nat.gcd_dvd_left c n)]
  · rintro ⟨d, c⟩ hx
    simp only [mem_sigma, Nat.mem_divisors] at hx
    obtain ⟨⟨hdn, -⟩, -⟩ := hx
    have hd : (d : ℝ) ≠ 0 := by
      have := Nat.pos_of_dvd_of_pos hdn hn
      positivity
    have hn' : (n : ℝ) ≠ 0 := by positivity
    congr 1
    rw [Nat.cast_mul, Nat.cast_div hdn hd]
    field_simp

lemma sum_cos (n : ℕ) (hn : 0 < n) :
    ∑ c ∈ Icc 1 n, Real.cos (2 * Real.pi * c / n) = if n = 1 then 1 else 0 := by
  split_ifs with h1
  · subst h1; simp
  have hn1 : 1 < n := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have key : ∀ c : ℕ, Real.cos (2 * Real.pi * c / n) = (ζ ^ c).re := by
    intro c
    rw [hζ, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  simp_rw [key, ← Complex.re_sum]
  have : ∑ c ∈ Icc 1 n, ζ ^ c = ζ * ∑ c ∈ range n, ζ ^ c := by
    rw [Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [this, hprim.geom_sum_eq_zero hn1, mul_zero, Complex.zero_re]

lemma partA (d : ℕ) (hd : 1 ≤ d) :
    ((μ d : ℤ) : ℝ) = ∑ c ∈ (Icc 1 d).filter (fun c => Nat.Coprime c d),
      Real.cos (2 * Real.pi * c / d) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := S)
    (g := fun n => if n = 1 then (1 : ℝ) else 0)).mp
    (fun n hn => (sum_S n hn).trans (sum_cos n hn)) d hd
  rw [← S, ← h, Finset.sum_eq_single ⟨d, 1⟩]
  · simp
  · rintro ⟨a, b⟩ hab hne
    by_cases hb : b = 1
    · subst hb
      simp only [Nat.mem_divisorsAntidiagonal, mul_one] at hab
      exact absurd (by rw [hab.1]) hne
    · simp [hb]
  · intro h'
    exact absurd (by simp; omega) h'

lemma partBij (d : ℕ) (hd : 1 ≤ d) :
    Set.BijOn (fun t : ℕ × ℕ × ℕ => t.1)
      {t | t.1 * t.2.1 = t.2.2 * d + 1 ∧ 1 ≤ t.1 ∧ t.1 ≤ d ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ d}
      {c | 1 ≤ c ∧ c ≤ d ∧ Nat.Coprime c d} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, c', k⟩ ⟨he, h1, h2, -, -⟩
    refine ⟨h1, h2, ?_⟩
    have g1 : Nat.gcd c d ∣ c * c' := Dvd.dvd.mul_right (Nat.gcd_dvd_left c d) _
    have g2 : Nat.gcd c d ∣ k * d := Dvd.dvd.mul_left (Nat.gcd_dvd_right c d) _
    rw [he] at g1
    exact Nat.dvd_one.mp ((Nat.dvd_add_right g2).mp g1)
  · rintro ⟨c, c1, k1⟩ hx ⟨c2', c2, k2⟩ hy hEq
    simp only [Set.mem_ofPred_eq] at hx hy hEq
    subst hEq
    obtain ⟨he1, h1, h2, h3, h4⟩ := hx
    obtain ⟨he2, -, -, h5, h6⟩ := hy
    have hcop : Nat.Coprime c d := by
      have g1 : Nat.gcd c d ∣ c * c1 := Dvd.dvd.mul_right (Nat.gcd_dvd_left c d) _
      have g2 : Nat.gcd c d ∣ k1 * d := Dvd.dvd.mul_left (Nat.gcd_dvd_right c d) _
      rw [he1] at g1
      exact Nat.dvd_one.mp ((Nat.dvd_add_right g2).mp g1)
    have hic : IsCoprime (d : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    have hdv : (d : ℤ) ∣ (c : ℤ) * ((c1 : ℤ) - c2) :=
      ⟨(k1 : ℤ) - k2, by
        have e1 : ((c * c1 : ℕ) : ℤ) = ((k1 * d + 1 : ℕ) : ℤ) := by rw [he1]
        have e2 : ((c * c2 : ℕ) : ℤ) = ((k2 * d + 1 : ℕ) : ℤ) := by rw [he2]
        push_cast at e1 e2
        linear_combination e1 - e2⟩
    have hz := Int.eq_zero_of_abs_lt_dvd (hic.dvd_of_dvd_mul_left hdv)
      (by rw [abs_lt]; constructor <;> omega)
    have hc12 : c1 = c2 := by omega
    subst hc12
    have : k1 * d = k2 * d := by omega
    have hk : k1 = k2 := Nat.eq_of_mul_eq_mul_right (by omega) this
    subst hk
    rfl
  · rintro c ⟨h1, h2, hcop⟩
    rcases Nat.lt_or_ge 1 d with hd1 | hd1
    · obtain ⟨m, hm, hmod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hd1
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hmod
      refine ⟨⟨c, m, c * m / d⟩, ⟨?_, h1, h2, Nat.one_le_iff_ne_zero.mpr hm0, hm.le⟩, rfl⟩
      have := Nat.div_add_mod (c * m) d
      rw [hmod] at this
      simp only
      linarith [Nat.mul_comm d (c * m / d)]
    · have hd' : d = 1 := by omega
      subst hd'
      have hc : c = 1 := by omega
      subst hc
      exact ⟨⟨1, 1, 0⟩, ⟨by norm_num, le_refl _, le_refl _, le_refl _, le_refl _⟩, rfl⟩

lemma partK (d c c' k : ℕ) (_hd : 1 ≤ d) (he : c * c' = k * d + 1) (_h1 : 1 ≤ c) (h2 : c ≤ d)
    (_h3 : 1 ≤ c') (h4 : c' ≤ d) : k < d := by
  by_contra hk
  push Not at hk
  have : c * c' ≤ d * d := Nat.mul_le_mul h2 h4
  nlinarith

lemma partB (a : ℕ) (_ha : 1 ≤ a) :
    Λ a = ∑ p ∈ a.divisorsAntidiagonal, ((μ p.1 : ℤ) : ℝ) * Real.log p.2 := by
  rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  simp [ArithmeticFunction.log_apply]

lemma sum_moebius_divisors (k : ℕ) :
    ∑ e ∈ k.divisors, ((μ e : ℤ) : ℝ) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

lemma inner_primePow (p k e : ℕ) (hp : p.Prime) (hk : 0 < k) (he : 1 ≤ e) :
    ∑ a ∈ (Icc 2 (p ^ k)).filter (fun a => a ^ e = p ^ k), Λ a =
      if e ∣ k then Real.log p else 0 := by
  split_ifs with hdvd
  · have hset : (Icc 2 (p ^ k)).filter (fun a => a ^ e = p ^ k) = {p ^ (k / e)} := by
      ext a
      simp only [mem_filter, mem_Icc, mem_singleton]
      have hpe : (p ^ (k / e)) ^ e = p ^ k := by
        rw [← pow_mul, Nat.div_mul_cancel hdvd]
      constructor
      · rintro ⟨-, ha⟩
        exact Nat.pow_left_injective (by omega) (ha.trans hpe.symm)
      · rintro rfl
        have hke : 0 < k / e := Nat.div_pos (Nat.le_of_dvd hk hdvd) he
        refine ⟨⟨?_, Nat.pow_le_pow_right hp.pos (Nat.div_le_self _ _)⟩, hpe⟩
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k / e) := Nat.pow_le_pow_right hp.pos hke
    rw [hset, sum_singleton, ArithmeticFunction.vonMangoldt_apply_pow
      (Nat.div_pos (Nat.le_of_dvd hk hdvd) he).ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
  · refine Finset.sum_eq_zero fun a ha => ?_
    exfalso
    simp only [mem_filter, mem_Icc] at ha
    obtain ⟨-, ha⟩ := ha
    have hadvd : a ∣ p ^ k := ha ▸ dvd_pow_self a (by omega)
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hadvd
    rw [← pow_mul] at ha
    have := Nat.pow_right_injective hp.two_le ha
    exact hdvd ⟨j, by rw [← this, mul_comm]⟩

lemma partC (n m : ℕ) (h2 : 2 ≤ m) (hm : m < 2 ^ n) :
    Real.log m * (if m.Prime then 1 else 0) =
      ∑ e ∈ Icc 1 n, ((μ e : ℤ) : ℝ) *
        ∑ a ∈ (Icc 2 m).filter (fun a => a ^ e = m), Λ a := by
  by_cases hpp : IsPrimePow m
  · obtain ⟨p, k, hp', hk, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp'
    have hkn : k < n := by
      have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt this hm)
    have hrhs : ∑ e ∈ Icc 1 n, ((μ e : ℤ) : ℝ) *
        ∑ a ∈ (Icc 2 (p ^ k)).filter (fun a => a ^ e = p ^ k), Λ a =
        Real.log p * ∑ e ∈ k.divisors, ((μ e : ℤ) : ℝ) := by
      rw [Finset.sum_congr rfl fun e he => by
        rw [inner_primePow p k e hp hk (mem_Icc.mp he).1]]
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfs : (Icc 1 n).filter (fun e => e ∣ k) = k.divisors := by
        ext e
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨-, h⟩; exact ⟨h, hk.ne'⟩
        · rintro ⟨h, -⟩
          have := Nat.le_of_dvd hk h
          have := Nat.pos_of_dvd_of_pos h hk
          exact ⟨⟨by omega, by omega⟩, h⟩
      rw [hfs]
      exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    rw [hrhs, sum_moebius_divisors]
    by_cases hk1 : k = 1
    · subst hk1; simp [hp]
    · have hnp : ¬ (p ^ k).Prime := by
        intro hq
        exact hk1 ((hq.pow_eq_iff.mp rfl).2)
      simp [hnp, hk1]
  · have hnp : ¬ m.Prime := fun h => hpp h.isPrimePow
    rw [if_neg hnp, mul_zero]
    symm
    refine Finset.sum_eq_zero fun e he => ?_
    have he1 := (mem_Icc.mp he).1
    rw [Finset.sum_eq_zero, mul_zero]
    intro a ha
    simp only [mem_filter] at ha
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
    intro hpa
    exact hpp (ha.2 ▸ hpa.pow (by omega))

end SubexpPrimes_L41

open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt in
theorem solution :
    (∀ d : ℕ, 1 ≤ d →
      ((μ d : ℤ) : ℝ) = ∑ c ∈ (Finset.Icc 1 d).filter (fun c => Nat.Coprime c d),
        Real.cos (2 * Real.pi * c / d)) ∧
    (∀ d : ℕ, 1 ≤ d →
      Set.BijOn (fun t : ℕ × ℕ × ℕ => t.1)
        {t | t.1 * t.2.1 = t.2.2 * d + 1 ∧ 1 ≤ t.1 ∧ t.1 ≤ d ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ d}
        {c | 1 ≤ c ∧ c ≤ d ∧ Nat.Coprime c d}) ∧
    (∀ d c c' k : ℕ, 1 ≤ d → c * c' = k * d + 1 → 1 ≤ c → c ≤ d → 1 ≤ c' → c' ≤ d → k < d) ∧
    (∀ a : ℕ, 1 ≤ a →
      Λ a = ∑ p ∈ a.divisorsAntidiagonal, ((μ p.1 : ℤ) : ℝ) * Real.log p.2) ∧
    (∀ n m : ℕ, 2 ≤ m → m < 2 ^ n →
      Real.log m * (if m.Prime then 1 else 0) =
        ∑ e ∈ Finset.Icc 1 n, ((μ e : ℤ) : ℝ) *
          ∑ a ∈ (Finset.Icc 2 m).filter (fun a => a ^ e = m), Λ a) :=
  ⟨SubexpPrimes_L41.partA, SubexpPrimes_L41.partBij, SubexpPrimes_L41.partK,
    SubexpPrimes_L41.partB, SubexpPrimes_L41.partC⟩
