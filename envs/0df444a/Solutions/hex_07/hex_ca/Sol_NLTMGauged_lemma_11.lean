-- Prove2me | solution 1 for NLTMGauged.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:54:05.272904+00:00
-- url     : https://prove2.me/submissions/57b818c4-f81c-402f-a036-f5d20120cb09

import Mathlib
import Definitions.hex_40.hex_b9.Def_NLTMGauged_Gauging

section P3
open Polynomial


namespace W77L11

/-! ## Totient growth -/

lemma totient_sq_bound (n : ℕ) :
    (Odd n → n ≤ (Nat.totient n) ^ 2) ∧ n ≤ 2 * (Nat.totient n) ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.totient_prime_pow hp hk]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hpj : p ^ j ≤ p ^ (2 * j) := Nat.pow_le_pow_right hp.pos (by omega)
    rcases hp.eq_two_or_odd' with rfl | hodd
    · refine ⟨fun h => ?_, ?_⟩
      · exfalso
        exact (Nat.not_even_iff_odd.mpr h) (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      · have e : (2 ^ j * (2 - 1)) ^ 2 = 2 ^ (2 * j) := by
          rw [show (2:ℕ) - 1 = 1 from rfl, mul_one, ← pow_mul, mul_comm]
        rw [e, pow_succ]
        omega
    · have hp3 : 3 ≤ p := by
        rcases hodd with ⟨r, hr⟩
        have := hp.two_le
        omega
      have hsq : p ≤ (p - 1) ^ 2 := by
        obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
        have e : r + 3 - 1 = r + 2 := by omega
        rw [e]
        nlinarith
      have main : p ^ (j + 1) ≤ (p ^ j * (p - 1)) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_succ]
        exact Nat.mul_le_mul hpj hsq
      exact ⟨fun _ => main, by omega⟩
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab, mul_pow]
    refine ⟨fun h => ?_, ?_⟩
    · rw [Nat.odd_mul] at h
      exact Nat.mul_le_mul (iha.1 h.1) (ihb.1 h.2)
    · rcases Nat.even_or_odd a with hae | hao
      · have hbo : Odd b := by
          rcases Nat.even_or_odd b with hbe | hbo
          · exfalso
            have h2a : 2 ∣ a := even_iff_two_dvd.mp hae
            have h2b : 2 ∣ b := even_iff_two_dvd.mp hbe
            have := Nat.dvd_gcd h2a h2b
            rw [hab] at this
            omega
          · exact hbo
        have := Nat.mul_le_mul iha.2 (ihb.1 hbo)
        linarith
      · have := Nat.mul_le_mul (iha.1 hao) ihb.2
        linarith

lemma exp_beats (t : ℕ) (ht : 13 ≤ t) : 4 * t ^ 2 * 3 ^ t < 5 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : 3 * (t + 1) ^ 2 ≤ 5 * t ^ 2 := by nlinarith
    calc 4 * (t + 1) ^ 2 * 3 ^ (t + 1) = 4 * (3 * (t + 1) ^ 2) * 3 ^ t := by ring
      _ ≤ 4 * (5 * t ^ 2) * 3 ^ t := by
        apply Nat.mul_le_mul_right
        omega
      _ = 5 * (4 * t ^ 2 * 3 ^ t) := by ring
      _ < 5 * 5 ^ t := by omega
      _ = 5 ^ (t + 1) := by ring


/-! ## Cyclotomic values -/

lemma root_ratio (x : ℝ) (hx : 2 ≤ x) (μ : ℂ) (hμ : ‖μ‖ = 1) :
    (5/3 : ℝ) * ‖(x : ℂ) - μ‖ ≤ ‖((x ^ 2 : ℝ) : ℂ) - μ‖ := by
  have h1 : μ.re ^ 2 + μ.im ^ 2 = 1 := by
    have := Complex.sq_norm μ
    rw [hμ, Complex.normSq_apply] at this
    nlinarith
  have hre1 : -1 ≤ μ.re := by nlinarith [sq_nonneg μ.im, sq_nonneg (μ.re + 1)]
  have hre2 : μ.re ≤ 1 := by nlinarith [sq_nonneg μ.im, sq_nonneg (μ.re - 1)]
  have hA : ‖(x : ℂ) - μ‖ ^ 2 = (x - μ.re) ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have hB : ‖((x ^ 2 : ℝ) : ℂ) - μ‖ ^ 2 = (x ^ 2 - μ.re) ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  have hx2 : 0 ≤ x - 2 := by linarith
  have f1 : 0 ≤ 9 * x ^ 4 - 43 * x ^ 2 + 50 * x - 16 := by
    have hc : 0 ≤ 9 * x ^ 3 + 18 * x ^ 2 - 7 * x + 36 := by nlinarith
    nlinarith [mul_nonneg hx2 hc]
  have fm1 : 0 ≤ 9 * x ^ 4 - 7 * x ^ 2 - 50 * x - 16 := by
    have hc : 0 ≤ 9 * x ^ 3 + 18 * x ^ 2 + 29 * x + 8 := by nlinarith
    nlinarith [mul_nonneg hx2 hc]
  have key : ((5/3 : ℝ) * ‖(x : ℂ) - μ‖) ^ 2 ≤ ‖((x ^ 2 : ℝ) : ℂ) - μ‖ ^ 2 := by
    rw [mul_pow, hA, hB]
    have ha : 0 ≤ 1 + μ.re := by linarith
    have hb : 0 ≤ 1 - μ.re := by linarith
    nlinarith [mul_nonneg ha f1, mul_nonneg hb fm1]
  have hn1 : 0 ≤ (5/3 : ℝ) * ‖(x : ℂ) - μ‖ := by positivity
  have hn2 : 0 ≤ ‖((x ^ 2 : ℝ) : ℂ) - μ‖ := norm_nonneg _
  nlinarith [key]

lemma cyc_ratio (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 2 ≤ x) :
    (5/3 : ℝ) ^ Nat.totient n * (cyclotomic n ℝ).eval x ≤ (cyclotomic n ℝ).eval (x ^ 2) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)) n :=
    Complex.isPrimitiveRoot_exp n hn.ne'
  have hpos1 : 0 < (cyclotomic n ℝ).eval x := cyclotomic_pos' n (by linarith)
  have hpos2 : 0 < (cyclotomic n ℝ).eval (x ^ 2) := cyclotomic_pos' n (by nlinarith)
  have e1 : ‖(cyclotomic n ℂ).eval (x : ℂ)‖ = (cyclotomic n ℝ).eval x := by
    rw [cyclotomic.eval_apply_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos1.le]
  have e2 : ‖(cyclotomic n ℂ).eval ((x ^ 2 : ℝ) : ℂ)‖ = (cyclotomic n ℝ).eval (x ^ 2) := by
    rw [cyclotomic.eval_apply_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos2.le]
  have hprod : ∀ y : ℂ, (cyclotomic n ℂ).eval y = ∏ μ ∈ primitiveRoots n ℂ, (y - μ) := by
    intro y
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  rw [← e1, ← e2, hprod, hprod, norm_prod, norm_prod, ← Complex.card_primitiveRoots n,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro μ _
    positivity
  · intro μ hμ
    have hμ' : IsPrimitiveRoot μ n := (mem_primitiveRoots hn).mp hμ
    exact root_ratio x hx μ (hμ'.norm'_eq_one hn.ne')

lemma cyc_two_mul_lower (ν : ℕ) (hν : 0 < ν) (x : ℝ) (hx : 2 ≤ x) :
    (5/3 : ℝ) ^ Nat.totient ν ≤ (cyclotomic (2 * ν) ℝ).eval x := by
  have h1 : 1 ≤ (cyclotomic ν ℝ).eval x := by
    have := sub_one_pow_totient_le_cyclotomic_eval (q := x) (by linarith) ν
    calc (1:ℝ) = 1 ^ Nat.totient ν := (one_pow _).symm
      _ ≤ (x - 1) ^ Nat.totient ν := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ ≤ _ := this
  have hr := cyc_ratio ν hν x hx
  have hpos1 : 0 < (cyclotomic ν ℝ).eval x := by linarith
  have hpow : 0 < (5/3 : ℝ) ^ Nat.totient ν := by positivity
  rcases Nat.even_or_odd ν with he | ho
  · have h2 : (2:ℕ) ∣ ν := even_iff_two_dvd.mp he
    have e := cyclotomic_expand_eq_cyclotomic Nat.prime_two h2 ℝ
    have ev : (cyclotomic (2 * ν) ℝ).eval x = (cyclotomic ν ℝ).eval (x ^ 2) := by
      rw [mul_comm, ← e, expand_eval]
    rw [ev]
    nlinarith
  · have h2 : ¬ (2:ℕ) ∣ ν := by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr ho
    have e := cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two h2 ℝ
    have ev : (cyclotomic ν ℝ).eval (x ^ 2) =
        (cyclotomic (2 * ν) ℝ).eval x * (cyclotomic ν ℝ).eval x := by
      rw [← expand_eval, e, eval_mul, mul_comm ν 2]
    rw [ev] at hr
    exact le_of_mul_le_mul_right hr hpos1


/-! ## Prime divisors of cyclotomic values -/

lemma primitive_of_dvd_cyc (K q p : ℕ) (hK : 0 < K) (hq : 1 ≤ q) (hp : p.Prime) (hpK : ¬ p ∣ K)
    (hdvd : (p : ℤ) ∣ (cyclotomic K ℤ).eval (q : ℤ)) :
    p ∣ q ^ K - 1 ∧ ∀ k, 1 ≤ k → k < K → ¬ p ∣ q ^ k - 1 := by
  have := Fact.mk hp
  have hroot : IsRoot (cyclotomic K (ZMod p)) (q : ZMod p) := by
    rw [IsRoot.def, ← map_cyclotomic_int K (ZMod p), eval_map,
      show ((q : ℕ) : ZMod p) = Int.castRingHom (ZMod p) (q : ℤ) by simp, eval₂_hom,
      Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd
  haveI : NeZero (K : ZMod p) := NeZero.of_not_dvd (ZMod p) hpK
  have hprim : IsPrimitiveRoot (q : ZMod p) K := isRoot_cyclotomic_iff.mp hroot
  have hcast : ∀ k, ((q ^ k - 1 : ℕ) : ZMod p) = (q : ZMod p) ^ k - 1 := by
    intro k
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq), Nat.cast_pow, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [← CharP.cast_eq_zero_iff (ZMod p) p, hcast, hprim.pow_eq_one, sub_self]
  · intro k hk1 hkK hdk
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, hcast, sub_eq_zero] at hdk
    exact hprim.pow_ne_one_of_pos_of_lt (by omega) hkK hdk

lemma sq_not_dvd_cyc (K q p : ℕ) (hK : 0 < K) (hq : 2 ≤ q) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpK : p ∣ K) (hdvd : (p : ℤ) ∣ (cyclotomic K ℤ).eval (q : ℤ)) :
    ¬ ((p : ℤ) ^ 2 ∣ (cyclotomic K ℤ).eval (q : ℤ)) := by
  have := Fact.mk hp
  obtain ⟨m, hKm⟩ := hpK
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hKm; omega
    · exact h
  have hmK : m < K := by
    rw [hKm]
    have := hp.two_le
    nlinarith
  have hmem : m ∈ K.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨⟨p, by rw [hKm, mul_comm]⟩, hmK⟩
  have h1 := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem
  have h2 := Polynomial.eval_dvd (x := (q : ℤ)) h1
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h2
  set y : ℤ := (q : ℤ) ^ m with hy
  set N : ℤ := (cyclotomic K ℤ).eval (q : ℤ) with hN
  have hS : (q : ℤ) ^ K - 1 = (y - 1) * ∑ i ∈ Finset.range p, y ^ i := by
    rw [hKm, mul_comm p m, pow_mul, mul_comm]
    exact (geom_sum_mul y p).symm
  have hy2 : 2 ≤ y := by
    have : (2:ℤ) ≤ (q:ℤ) := by exact_mod_cast hq
    calc (2:ℤ) ≤ (q:ℤ) := this
      _ = (q:ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (q:ℤ) ^ m := pow_le_pow_right₀ (by linarith) hm0
  have hy1 : y - 1 ≠ 0 := by omega
  have hNS : N ∣ ∑ i ∈ Finset.range p, y ^ i := by
    rw [hS] at h2
    exact (mul_dvd_mul_iff_left hy1).mp h2
  -- y ≡ 1 mod p
  have hpy : (p : ℤ) ∣ y - 1 := by
    have hpK' : (p : ℤ) ∣ y ^ p - 1 := by
      have : (p:ℤ) ∣ (q : ℤ) ^ K - 1 := dvd_trans hdvd (dvd_trans (dvd_mul_left N _) h2)
      rw [hKm, mul_comm p m, pow_mul] at this
      exact this
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hpK' ⊢
    push_cast at hpK' ⊢
    rw [ZMod.pow_card] at hpK'
    exact hpK'
  obtain ⟨t, ht⟩ := hpy
  have key : ∀ i : ℕ, (p : ℤ) ^ 2 ∣ y ^ i - 1 - i * p * t := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e : y ^ (i + 1) - 1 - ((i + 1 : ℕ) : ℤ) * p * t =
          y * (y ^ i - 1 - i * p * t) + i * t ^ 2 * (p : ℤ) ^ 2 := by
        have hy' : y = 1 + p * t := by linarith
        push_cast
        rw [hy']
        ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right ih y) (dvd_mul_left _ _)
  obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · exact h
  have hsumid : (∑ i ∈ Finset.range p, (i : ℤ)) = p * r := by
    have h := Finset.sum_range_id_mul_two p
    have h' : (∑ i ∈ Finset.range p, i) = p * r := by
      rw [hr] at h ⊢
      have : (2 * r + 1) * (2 * r + 1 - 1) = (2 * r + 1) * r * 2 := by
        rw [show 2 * r + 1 - 1 = 2 * r by omega]; ring
      rw [this] at h
      omega
    rw [← Nat.cast_sum, h']
    push_cast
    ring
  have hSp : (p : ℤ) ^ 2 ∣ (∑ i ∈ Finset.range p, y ^ i) - p := by
    have e : (∑ i ∈ Finset.range p, y ^ i) - p =
        (∑ i ∈ Finset.range p, (y ^ i - 1 - i * p * t)) + (r * t) * (p : ℤ) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hsumid]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [e]
    exact dvd_add (Finset.dvd_sum fun i _ => key i) (dvd_mul_left _ _)
  intro hsq
  have h3 : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
    have := dvd_trans hsq hNS
    have h4 := dvd_sub this hSp
    simpa using h4
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [pow_two] at h3
  have : (p : ℤ) ∣ 1 := by
    have h5 : (p : ℤ) * p ∣ p * 1 := by simpa using h3
    exact (mul_dvd_mul_iff_left hp0).mp h5
  have := Int.eq_one_of_dvd_one (by positivity) this
  have := hp.one_lt
  omega


theorem part3 : ∀ h : ℕ, 1 ≤ h → ∃ ν₀ : ℕ, ∀ ν, ν₀ ≤ ν → ∃ p : ℕ, p.Prime ∧
    p ∣ (2 ^ h) ^ (2 * ν) - 1 ∧ ∀ k, 1 ≤ k → k < 2 * ν → ¬ p ∣ (2 ^ h) ^ k - 1 := by
  intro h hh
  refine ⟨400, fun ν hν => ?_⟩
  have hq2 : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  set q := 2 ^ h with hq
  set K := 2 * ν with hK
  have hK0 : 0 < K := by omega
  set Nz : ℤ := (cyclotomic K ℤ).eval (q : ℤ) with hNz
  have hNzR : (Nz : ℝ) = (cyclotomic K ℝ).eval (q : ℝ) := by
    have := cyclotomic.eval_apply (q : ℤ) K (Int.castRingHom ℝ)
    simp only [eq_intCast, Int.cast_natCast] at this
    rw [hNz]
    exact this.symm
  have hlow : (5/3 : ℝ) ^ Nat.totient ν ≤ (Nz : ℝ) := by
    rw [hNzR]
    exact cyc_two_mul_lower ν (by omega) q (by exact_mod_cast hq2)
  obtain ⟨-, htot⟩ := totient_sq_bound ν
  set t := Nat.totient ν with htdef
  have ht13 : 13 ≤ t := by nlinarith
  have hexp := exp_beats t ht13
  have hNK : (K : ℝ) < (Nz : ℝ) := by
    have h1 : (K : ℝ) * 3 ^ t < 5 ^ t := by
      have hK4 : (K : ℝ) ≤ 4 * t ^ 2 := by
        have : K ≤ 4 * t ^ 2 := by omega
        exact_mod_cast this
      have h2 : ((4 * t ^ 2 * 3 ^ t : ℕ) : ℝ) < ((5 ^ t : ℕ) : ℝ) := by exact_mod_cast hexp
      push_cast at h2
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 3) t]
    have h3 : (5/3 : ℝ) ^ t = 5 ^ t / 3 ^ t := by rw [div_pow]
    have h4 : (K : ℝ) < (5/3 : ℝ) ^ t := by
      rw [h3, lt_div_iff₀ (by positivity)]
      exact h1
    linarith
  have hNzpos : 0 < Nz := by
    have : (0:ℝ) < (Nz : ℝ) := by
      have : (0:ℝ) ≤ K := by positivity
      linarith
    exact_mod_cast this
  by_contra hcon
  push Not at hcon
  set N := Nz.natAbs with hN
  have hNN : (N : ℤ) = Nz := Int.natAbs_of_nonneg hNzpos.le
  have hN0 : N ≠ 0 := by omega
  have hNdvdX : Nz ∣ (q : ℤ) ^ K - 1 := by
    have := Polynomial.eval_dvd (x := (q : ℤ)) (cyclotomic.dvd_X_pow_sub_one K ℤ)
    simpa only [eval_sub, eval_pow, eval_X, eval_one] using this
  have hfac : ∀ p, p.Prime → p ∣ N → p ∣ K ∧ ¬ p ^ 2 ∣ N := by
    intro p hp hpN
    have hpNz : (p : ℤ) ∣ Nz := by
      rw [← hNN]
      exact_mod_cast hpN
    have hpK : p ∣ K := by
      by_contra hpK
      obtain ⟨h1, h2⟩ := primitive_of_dvd_cyc K q p hK0 (by omega) hp hpK hpNz
      obtain ⟨k, hk1, hk2, hk3⟩ := hcon p hp h1
      exact h2 k hk1 hk2 hk3
    refine ⟨hpK, ?_⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2X : (2:ℤ) ∣ (q : ℤ) ^ K - 1 := dvd_trans hpNz hNdvdX
      have h2q : (2:ℤ) ∣ (q : ℤ) ^ K := by
        have : (2:ℤ) ∣ (q:ℤ) := by
          rw [hq]
          push_cast
          exact dvd_pow_self 2 (by omega)
        exact dvd_pow this (by omega)
      have := dvd_sub h2q h2X
      norm_num at this
    intro hsq
    apply sq_not_dvd_cyc K q p hK0 hq2 hp hp2 hpK hpNz
    rw [← hNz, ← hNN]
    exact_mod_cast hsq
  have hNdvd : N ∣ K := by
    rw [← Nat.factorization_le_iff_dvd hN0 hK0.ne']
    rw [Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · by_cases hpN : p ∣ N
      · obtain ⟨hpK, hsq⟩ := hfac p hp hpN
        have h1 : N.factorization p ≤ 1 := by
          by_contra hc
          push Not at hc
          exact hsq ((hp.pow_dvd_iff_le_factorization hN0).mpr hc)
        have h2 : 1 ≤ K.factorization p := (hp.dvd_iff_one_le_factorization hK0.ne').mp hpK
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpN]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime N hp]
      exact Nat.zero_le _
  have h1 : (N : ℝ) ≤ K := by exact_mod_cast Nat.le_of_dvd hK0 hNdvd
  have h2 : (N : ℝ) = (Nz : ℝ) := by
    rw [← hNN]
    norm_cast
  linarith

end W77L11

end P3

section P2

namespace W77L11

theorem part2 : ∀ h ν p : ℕ, 1 ≤ h → 2 ≤ ν → p.Prime → p ∣ (2 ^ h) ^ (2 * ν) - 1 →
    (∀ k, 1 ≤ k → k < 2 * ν → ¬ p ∣ (2 ^ h) ^ k - 1) →
    2 * ν + 1 ≤ p ∧ p ∣ ((2 ^ h) ^ (2 * ν) - 1) / (2 ^ h + 1) := by
  intro h ν p hh hν hp hdiv hmin
  have hq1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  set q := 2 ^ h with hq
  have := Fact.mk hp
  have hcast : ∀ k, ((q ^ k - 1 : ℕ) : ZMod p) = (q : ZMod p) ^ k - 1 := by
    intro k
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq1), Nat.cast_pow, Nat.cast_one]
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have h1 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdiv
    rw [hcast, h0, zero_pow (by omega), zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hp2 := hp.two_le
    apply hmin (p - 1) (by omega) (by omega)
    rw [← CharP.cast_eq_zero_iff (ZMod p) p, hcast, ZMod.pow_card_sub_one_eq_one hq0, sub_self]
  · have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      have : q ^ 2 = q * q := by ring
      rw [this]
      zify [hq1, Nat.one_le_pow 2 q hq1, Nat.mul_le_mul hq1 hq1]
      push_cast
      ring
    have hd1 : q ^ 2 - 1 ∣ q ^ (2 * ν) - 1 := by
      have e : q ^ (2 * ν) = (q ^ 2) ^ ν := pow_mul q 2 ν
      rw [e]
      have := Nat.sub_dvd_pow_sub_pow (q ^ 2) 1 ν
      rwa [one_pow] at this
    have hd2 : q + 1 ∣ q ^ (2 * ν) - 1 := dvd_trans ⟨q - 1, hsq⟩ hd1
    obtain ⟨M, hM⟩ := hd2
    have hpos : 0 < q + 1 := by omega
    rw [hM, Nat.mul_div_cancel_left M hpos]
    rw [hM] at hdiv
    rcases (Nat.Prime.dvd_mul hp).mp hdiv with h1 | h1
    · exfalso
      apply hmin 2 (by norm_num) (by omega)
      rw [hsq]
      exact dvd_mul_of_dvd_left h1 _
    · exact h1

end W77L11

end P2

section P1
open Matrix NLTMGauged NLTMGauged.GaugingData


namespace W77G

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

lemma trPhase_add (a b : F) : trPhase (a + b) = trPhase a * trPhase b := by
  unfold trPhase
  rw [map_add, ZMod.val_add, ← pow_add,
    neg_one_pow_eq_pow_mod_two (n := (Algebra.trace (ZMod 2) F a).val +
      (Algebra.trace (ZMod 2) F b).val)]

lemma trPhase_zero : trPhase (0 : F) = 1 := by
  unfold trPhase
  simp

lemma norm_trPhase (a : F) : ‖trPhase a‖ = 1 := by
  unfold trPhase
  simp [norm_pow]

lemma trPhase_neg_exists (t : F) (ht : t ≠ 0) : ∃ β : F, trPhase (t * β) = -1 := by
  have htr := (traceForm_nondegenerate (ZMod 2) F).1 t
  by_contra hcon
  push Not at hcon
  apply ht
  apply htr
  intro β
  rw [Algebra.traceForm_apply]
  have h := hcon β
  unfold trPhase at h
  generalize Algebra.trace (ZMod 2) F (t * β) = z at h ⊢
  fin_cases z
  · rfl
  · exfalso
    apply h
    have e : ZMod.val ((fun i => i) (⟨1, by norm_num⟩ : Fin 2) : ZMod 2) = 1 := rfl
    rw [e, pow_one]

/-! ## Signed shifts and the sum-of-squares identity -/

lemma sos_shift {G : Type} [Fintype G] (M : Matrix G G ℂ) (s : G ≃ G) (ph : G → ℂ)
    (hph : ∀ y, ‖ph y‖ = 1) (ψ : G → ℂ) (hM : ∀ y, (M *ᵥ ψ) (s y) = ph y * ψ y) :
    (star ψ ⬝ᵥ ψ - star ψ ⬝ᵥ (M *ᵥ ψ)).re = (1/2) * ∑ y, ‖ψ (s y) - ph y * ψ y‖ ^ 2 := by
  have e1 : star ψ ⬝ᵥ (M *ᵥ ψ) = ∑ y, star (ψ (s y)) * (ph y * ψ y) := by
    rw [dotProduct, ← Equiv.sum_comp s]
    simp only [Pi.star_apply, hM]
  have e2 : (star ψ ⬝ᵥ ψ).re = ∑ y, Complex.normSq (ψ y) := by
    rw [dotProduct, Complex.re_sum]
    congr 1
    ext y
    simp only [Pi.star_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj]
    simp
  have e3 : ∑ y, Complex.normSq (ψ (s y)) = ∑ y, Complex.normSq (ψ y) :=
    Equiv.sum_comp s (fun y => Complex.normSq (ψ y))
  rw [Complex.sub_re, e1, e2, Complex.re_sum]
  have e4 : ∀ y, ‖ψ (s y) - ph y * ψ y‖ ^ 2 = Complex.normSq (ψ (s y)) + Complex.normSq (ψ y)
      - 2 * (star (ψ (s y)) * (ph y * ψ y)).re := by
    intro y
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul]
    have hn : Complex.normSq (ph y) = 1 := by
      rw [← Complex.sq_norm, hph y]
      norm_num
    rw [hn, one_mul]
    congr 2
    rw [Complex.star_def, ← Complex.conj_re]
    congr 1
    simp [map_mul, mul_comm]
  simp only [e4]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e3, ← Finset.mul_sum]
  ring


/-! ## The generators as signed shifts -/

variable (D : GaugingData F) (lam : (Fin D.e2 → F) →ₗ[F] F)

/-- The translation vector of the generator `Ã_{α g}`. -/
def tau (α : F) : (Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) → D.GConfig
  | Sum.inl v => (D.dA1 *ᵥ (α • Pi.single v 1), 0, 0)
  | Sum.inr (Sum.inl v) => (0, D.dB1 *ᵥ (α • Pi.single v 1), 0)
  | Sum.inr (Sum.inr w) => (0, 0, D.dE2 *ᵥ (α • Pi.single w 1))

/-- The phase of the generator `Ã_{α g}` at the source configuration `y`. -/
noncomputable def ph (α : F) : (Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) → D.GConfig → ℂ
  | Sum.inl v, y => trPhase (D.T1 (α • Pi.single v 1) y.2.1 y.2.2)
  | Sum.inr (Sum.inl v), y => trPhase (D.T2 y.1 (α • Pi.single v 1) y.2.2)
  | Sum.inr (Sum.inr w), y => trPhase (D.T3 y.1 y.2.1 (α • Pi.single w 1) - lam (α • Pi.single w 1))

lemma norm_ph (α : F) (g : Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) (y : D.GConfig) :
    ‖ph D lam α g y‖ = 1 := by
  rcases g with v | v | w <;> exact norm_trPhase _

lemma add_tau (α : F) (g : Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) (y : D.GConfig) :
    y + tau D α g = match g with
      | Sum.inl v => (y.1 + D.dA1 *ᵥ (α • Pi.single v 1), y.2.1, y.2.2)
      | Sum.inr (Sum.inl v) => (y.1, y.2.1 + D.dB1 *ᵥ (α • Pi.single v 1), y.2.2)
      | Sum.inr (Sum.inr w) => (y.1, y.2.1, y.2.2 + D.dE2 *ᵥ (α • Pi.single w 1)) := by
  rcases g with v | v | w <;> simp [tau, Prod.ext_iff]

lemma dX_shift (α : F) (g : Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) (ψ : D.GConfig → ℂ)
    (y : D.GConfig) :
    (D.dressedX lam α g *ᵥ ψ) (y + tau D α g) = ph D lam α g y * ψ y := by
  rw [add_tau]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · rcases g with v | v | w <;> simp [dressedX, ph]
  · intro x _ hx
    rcases g with v | v | w <;>
    · simp only [dressedX, Matrix.of_apply]
      rw [if_neg, zero_mul]
      intro h
      apply hx
      simp only [Prod.ext_iff] at h
      ext1
      · first | exact (add_right_cancel h.1).symm | exact h.1.symm
      ext1
      · first | exact (add_right_cancel h.2.1).symm | exact h.2.1.symm
      · first | exact (add_right_cancel h.2.2).symm | exact h.2.2.symm
  · simp


/-! ## The Z-check terms -/

/-- The condition that the Z-check `r` is violated at `x`. -/
def zc : (Fin D.a3 ⊕ Fin D.b3 ⊕ Fin D.e4) → D.GConfig → Prop
  | Sum.inl r, x => (D.dA2 *ᵥ x.1) r ≠ 0
  | Sum.inr (Sum.inl r), x => (D.dB2 *ᵥ x.2.1) r ≠ 0
  | Sum.inr (Sum.inr r), x => (D.dE3 *ᵥ x.2.2) r ≠ 0

open scoped Classical in
lemma zT_apply (r : Fin D.a3 ⊕ Fin D.b3 ⊕ Fin D.e4) (ψ : D.GConfig → ℂ) (x : D.GConfig) :
    (D.zTerm r *ᵥ ψ) x = if zc D r x then ψ x else 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · rcases r with r | r | r <;> (simp [zTerm, zc]; split_ifs <;> simp_all)
  · intro y _ hy
    rcases r with r | r | r <;> simp [zTerm, Ne.symm hy]
  · simp

open scoped Classical in
lemma zT_re (r : Fin D.a3 ⊕ Fin D.b3 ⊕ Fin D.e4) (ψ : D.GConfig → ℂ) :
    (star ψ ⬝ᵥ (D.zTerm r *ᵥ ψ)).re = ∑ x, if zc D r x then Complex.normSq (ψ x) else 0 := by
  rw [dotProduct, Complex.re_sum]
  congr 1
  ext x
  rw [zT_apply]
  split_ifs
  · simp only [Pi.star_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj]
    simp
  · simp

lemma zT_nonneg (r : Fin D.a3 ⊕ Fin D.b3 ⊕ Fin D.e4) (ψ : D.GConfig → ℂ) :
    0 ≤ (star ψ ⬝ᵥ (D.zTerm r *ᵥ ψ)).re := by
  classical
  rw [zT_re]
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_rfl

lemma zT_zero (r : Fin D.a3 ⊕ Fin D.b3 ⊕ Fin D.e4) (ψ : D.GConfig → ℂ)
    (h : (star ψ ⬝ᵥ (D.zTerm r *ᵥ ψ)).re = 0) : ∀ x, zc D r x → ψ x = 0 := by
  classical
  rw [zT_re] at h
  intro x hx
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl)).mp h x (Finset.mem_univ x)
  rw [if_pos hx] at h2
  exact Complex.normSq_eq_zero.mp h2

lemma zT_kill (r : Fin D.a3 ⊕ Fin D.b3 ⊕ Fin D.e4) (ψ : D.GConfig → ℂ)
    (h : ∀ x, zc D r x → ψ x = 0) : D.zTerm r *ᵥ ψ = 0 := by
  classical
  funext x
  rw [zT_apply]
  split_ifs with hx
  · exact h x hx
  · rfl

/-! ## The X-type terms -/

/-- The X-type term `I − (1/q) Σ_α Ã_{α g}`. -/
noncomputable def Xterm (g : Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) : Matrix D.GConfig D.GConfig ℂ :=
  1 - ((Fintype.card F : ℂ)⁻¹) • ∑ α : F, D.dressedX lam α g

lemma Xterm_re (g : Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) (ψ : D.GConfig → ℂ) :
    (star ψ ⬝ᵥ (Xterm D lam g *ᵥ ψ)).re = (Fintype.card F : ℝ)⁻¹ *
      ∑ α : F, (1/2) * ∑ y, ‖ψ (y + tau D α g) - ph D lam α g y * ψ y‖ ^ 2 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : star ψ ⬝ᵥ (Xterm D lam g *ᵥ ψ) = ((Fintype.card F : ℂ)⁻¹) *
      ∑ α : F, (star ψ ⬝ᵥ ψ - star ψ ⬝ᵥ (D.dressedX lam α g *ᵥ ψ)) := by
    rw [Xterm, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hq), one_mul, smul_eq_mul]
  have e' : ((Fintype.card F : ℂ)⁻¹) = (((Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, e', Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  exact sos_shift (D.dressedX lam α g) (Equiv.addRight (tau D α g)) (ph D lam α g)
    (norm_ph D lam α g) ψ (fun y => dX_shift D lam α g ψ y)

lemma Xterm_nonneg (g : Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) (ψ : D.GConfig → ℂ) :
    0 ≤ (star ψ ⬝ᵥ (Xterm D lam g *ᵥ ψ)).re := by
  rw [Xterm_re]
  positivity

lemma Xterm_zero (g : Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) (ψ : D.GConfig → ℂ)
    (h : (star ψ ⬝ᵥ (Xterm D lam g *ᵥ ψ)).re = 0) :
    ∀ α y, ψ (y + tau D α g) = ph D lam α g y * ψ y := by
  rw [Xterm_re] at h
  have hq : (0:ℝ) < (Fintype.card F : ℝ)⁻¹ := by
    have : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  have h1 : ∑ α : F, (1/2 : ℝ) * ∑ y, ‖ψ (y + tau D α g) - ph D lam α g y * ψ y‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h with h0 | h0
    · linarith
    · exact h0
  intro α y
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => by positivity)).mp h1 α
    (Finset.mem_univ α)
  have h3 : ∑ y, ‖ψ (y + tau D α g) - ph D lam α g y * ψ y‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h2 with h0 | h0
    · norm_num at h0
    · exact h0
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => by positivity)).mp h3 y
    (Finset.mem_univ y)
  have h5 : ‖ψ (y + tau D α g) - ph D lam α g y * ψ y‖ = 0 := by
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h4
  exact sub_eq_zero.mp (norm_eq_zero.mp h5)

lemma Xterm_kill (g : Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) (ψ : D.GConfig → ℂ)
    (h : ∀ α y, ψ (y + tau D α g) = ph D lam α g y * ψ y) : Xterm D lam g *ᵥ ψ = 0 := by
  have hfix : ∀ α, D.dressedX lam α g *ᵥ ψ = ψ := by
    intro α
    funext x
    have e : x = (x - tau D α g) + tau D α g := by abel
    rw [e, dX_shift, h]
  have hq : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Xterm, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [hfix, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hq, one_smul, sub_self]

lemma ham_eq : D.gaugedHam lam = ∑ r, D.zTerm r + ∑ g, Xterm D lam g := rfl

/-- Characterization of the gauged code. -/
theorem code_iff (ψ : D.GConfig → ℂ) :
    ψ ∈ D.gaugedCode lam ↔ (∀ r x, zc D r x → ψ x = 0) ∧
      (∀ α g y, ψ (y + tau D α g) = ph D lam α g y * ψ y) := by
  constructor
  · intro hψ
    have h0 : D.gaugedHam lam *ᵥ ψ = 0 := by
      have := hψ
      simp only [gaugedCode, LinearMap.mem_ker, Matrix.toLin'_apply] at this
      exact this
    have hE : (star ψ ⬝ᵥ (D.gaugedHam lam *ᵥ ψ)).re = 0 := by rw [h0]; simp
    rw [ham_eq, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec, dotProduct_add,
      dotProduct_sum, dotProduct_sum, Complex.add_re, Complex.re_sum, Complex.re_sum] at hE
    have hZ := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => zT_nonneg D r ψ)
    have hX := Finset.sum_nonneg (fun g (_ : g ∈ Finset.univ) => Xterm_nonneg D lam g ψ)
    have hZ0 : ∑ r, (star ψ ⬝ᵥ (D.zTerm r *ᵥ ψ)).re = 0 := by linarith
    have hX0 : ∑ g, (star ψ ⬝ᵥ (Xterm D lam g *ᵥ ψ)).re = 0 := by linarith
    refine ⟨fun r => zT_zero D r ψ ((Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ => zT_nonneg D r ψ)).mp hZ0 r (Finset.mem_univ r)), fun α g => Xterm_zero D lam g ψ
      ((Finset.sum_eq_zero_iff_of_nonneg (fun g _ => Xterm_nonneg D lam g ψ)).mp hX0 g
        (Finset.mem_univ g)) α⟩
  · rintro ⟨hz, hx⟩
    simp only [gaugedCode, LinearMap.mem_ker, Matrix.toLin'_apply]
    rw [ham_eq, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
    simp only [zT_kill D _ ψ (hz _), Xterm_kill D lam _ ψ (fun α y => hx α _ y),
      Finset.sum_const_zero, add_zero]


/-! ## General moves -/

lemma move_general {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type}
    (sh : (ι → F) → G → G) (φ : (ι → F) → G → F) (ψ : G → ℂ)
    (hsh0 : ∀ y, sh 0 y = y) (hshadd : ∀ u u' y, sh (u + u') y = sh u (sh u' y))
    (hφ0 : ∀ y, φ 0 y = 0) (hφadd : ∀ u u' y, φ (u + u') y = φ u y + φ u' y)
    (hφinv : ∀ u u' y, φ u (sh u' y) = φ u y)
    (hbase : ∀ i (α : F) y, ψ (sh (α • Pi.single i 1) y) =
      trPhase (φ (α • Pi.single i 1) y) * ψ y) :
    ∀ u y, ψ (sh u y) = trPhase (φ u y) * ψ y := by
  intro u
  have hu : u = ∑ i, u i • (Pi.single i (1 : F) : ι → F) := by
    conv_lhs => rw [← Finset.univ_sum_single u]
    apply Finset.sum_congr rfl
    intro i _
    funext j
    simp [Pi.single_apply]
  rw [hu]
  apply Finset.sum_induction _ (fun u => ∀ y, ψ (sh u y) = trPhase (φ u y) * ψ y)
  · intro a b ha hb y
    rw [hshadd, ha, hb, hφinv, hφadd, trPhase_add]
    ring
  · intro y
    rw [hsh0, hφ0, trPhase_zero, one_mul]
  · intro i _ y
    exact hbase i (u i) y

/-- The phase accumulated along the path `E`-move, `B`-move, `A`-move from `y`. -/
def Phi (y : D.GConfig) (u : Fin D.a1 → F) (v : Fin D.b1 → F) (w : Fin D.e2 → F) : F :=
  D.T1 u (y.2.1 + D.dB1 *ᵥ v) (y.2.2 + D.dE2 *ᵥ w) + D.T2 y.1 v (y.2.2 + D.dE2 *ᵥ w) +
    D.T3 y.1 y.2.1 w - lam w

/-- The configuration `y + δ(u, v, w)`. -/
def shift (y : D.GConfig) (u : Fin D.a1 → F) (v : Fin D.b1 → F) (w : Fin D.e2 → F) :
    D.GConfig :=
  (y.1 + D.dA1 *ᵥ u, y.2.1 + D.dB1 *ᵥ v, y.2.2 + D.dE2 *ᵥ w)

theorem move_all (ψ : D.GConfig → ℂ) (hψ : ψ ∈ D.gaugedCode lam) (y : D.GConfig)
    (u : Fin D.a1 → F) (v : Fin D.b1 → F) (w : Fin D.e2 → F) :
    ψ (shift D y u v w) = trPhase (Phi D lam y u v w) * ψ y := by
  obtain ⟨-, hx⟩ := (code_iff D lam ψ).mp hψ
  have hA := move_general (fun u (y : D.GConfig) => (y.1 + D.dA1 *ᵥ u, y.2.1, y.2.2))
    (fun u (y : D.GConfig) => D.T1 u y.2.1 y.2.2) ψ
    (fun y => by simp) (fun u u' y => by simp [Matrix.mulVec_add, add_comm, add_left_comm])
    (fun y => by simp) (fun u u' y => by simp) (fun u u' y => rfl)
    (fun i α y => by
      have := hx α (Sum.inl i) y
      rw [add_tau] at this
      exact this)
  have hB := move_general (fun v (y : D.GConfig) => (y.1, y.2.1 + D.dB1 *ᵥ v, y.2.2))
    (fun v (y : D.GConfig) => D.T2 y.1 v y.2.2) ψ
    (fun y => by simp) (fun u u' y => by simp [Matrix.mulVec_add, add_comm, add_left_comm])
    (fun y => by simp) (fun u u' y => by simp) (fun u u' y => rfl)
    (fun i α y => by
      have := hx α (Sum.inr (Sum.inl i)) y
      rw [add_tau] at this
      exact this)
  have hE := move_general (fun w (y : D.GConfig) => (y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w))
    (fun w (y : D.GConfig) => D.T3 y.1 y.2.1 w - lam w) ψ
    (fun y => by simp) (fun u u' y => by simp [Matrix.mulVec_add, add_comm, add_left_comm])
    (fun y => by simp) (fun u u' y => by simp; ring) (fun u u' y => rfl)
    (fun i α y => by
      have := hx α (Sum.inr (Sum.inr i)) y
      rw [add_tau] at this
      exact this)
  have e : shift D y u v w = (((y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w).1,
      (y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w).2.1 + D.dB1 *ᵥ v,
      (y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w).2.2).1 + D.dA1 *ᵥ u,
      ((y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w).1,
      (y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w).2.1 + D.dB1 *ᵥ v,
      (y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w).2.2).2.1,
      ((y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w).1,
      (y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w).2.1 + D.dB1 *ᵥ v,
      (y.1, y.2.1, y.2.2 + D.dE2 *ᵥ w).2.2).2.2) := rfl
  rw [e, hA, hB, hE]
  have e2 : y = (y.1, y.2.1, y.2.2) := rfl
  simp only [Phi]
  rw [add_sub_assoc, trPhase_add, trPhase_add]
  ring


/-! ## Cocycles, good configurations -/

/-- `x` is a cocycle configuration (all Z-checks satisfied). -/
def Zc (x : D.GConfig) : Prop :=
  D.dA2 *ᵥ x.1 = 0 ∧ D.dB2 *ᵥ x.2.1 = 0 ∧ D.dE3 *ᵥ x.2.2 = 0

/-- `x` is good: a cocycle configuration whose holonomies are trivial. -/
def Good (x : D.GConfig) : Prop :=
  Zc D x ∧ (∀ u, D.dA1 *ᵥ u = 0 → D.T1 u x.2.1 x.2.2 = 0) ∧
    (∀ v, D.dB1 *ᵥ v = 0 → D.T2 x.1 v x.2.2 = 0) ∧
    (∀ w, D.dE2 *ᵥ w = 0 → D.T3 x.1 x.2.1 w = lam w)

lemma not_Zc_zc (x : D.GConfig) (h : ¬ Zc D x) : ∃ r, zc D r x := by
  by_contra hcon
  push Not at hcon
  apply h
  refine ⟨?_, ?_, ?_⟩
  · funext r
    by_contra hr
    exact hcon (Sum.inl r) hr
  · funext r
    by_contra hr
    exact hcon (Sum.inr (Sum.inl r)) hr
  · funext r
    by_contra hr
    exact hcon (Sum.inr (Sum.inr r)) hr

lemma Zc_not_zc (x : D.GConfig) (h : Zc D x) (r : Fin D.a3 ⊕ Fin D.b3 ⊕ Fin D.e4) :
    ¬ zc D r x := by
  rcases r with r | r | r
  · simp [zc, h.1]
  · simp [zc, h.2.1]
  · simp [zc, h.2.2]

lemma Zc_shift (hcx : D.IsComplex) (y : D.GConfig) (u : Fin D.a1 → F) (v : Fin D.b1 → F)
    (w : Fin D.e2 → F) (hy : Zc D y) : Zc D (shift D y u v w) := by
  obtain ⟨h1, h2, h3⟩ := hcx
  refine ⟨?_, ?_, ?_⟩
  · simp only [shift, Matrix.mulVec_add, Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec, add_zero,
      hy.1]
  · simp only [shift, Matrix.mulVec_add, Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec, add_zero,
      hy.2.1]
  · simp only [shift, Matrix.mulVec_add, Matrix.mulVec_mulVec, h3, Matrix.zero_mulVec, add_zero,
      hy.2.2]

lemma Good_shift (hcx : D.IsComplex) (hcom : D.Commutes) (y : D.GConfig) (u : Fin D.a1 → F)
    (v : Fin D.b1 → F) (w : Fin D.e2 → F) (hy : Good D lam y) :
    Good D lam (shift D y u v w) := by
  obtain ⟨hc1, hc2, hc3⟩ := hcom
  obtain ⟨hZ, hg1, hg2, hg3⟩ := hy
  have hZ' := Zc_shift D hcx y u v w hZ
  refine ⟨hZ', ?_, ?_, ?_⟩
  · intro ub hub
    simp only [shift]
    have hE : D.dE3 *ᵥ (y.2.2 + D.dE2 *ᵥ w) = 0 := hZ'.2.2
    have e1 : D.T1 ub (D.dB1 *ᵥ v) (y.2.2 + D.dE2 *ᵥ w) = 0 := by
      rw [← hc1 ub v _ hE, hub, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    have e2 : D.T1 ub y.2.1 (D.dE2 *ᵥ w) = 0 := by
      rw [← hc2 ub y.2.1 w hZ.2.1, hub, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    simp only [map_add, LinearMap.add_apply] at e1 e2 ⊢
    rw [hg1 ub hub]
    linear_combination e1 + e2
  · intro vb hvb
    simp only [shift]
    have hE : D.dE3 *ᵥ (y.2.2 + D.dE2 *ᵥ w) = 0 := hZ'.2.2
    have e1 : D.T2 (D.dA1 *ᵥ u) vb (y.2.2 + D.dE2 *ᵥ w) = 0 := by
      rw [hc1 u vb _ hE, hvb, map_zero, LinearMap.zero_apply]
    have e2 : D.T2 y.1 vb (D.dE2 *ᵥ w) = 0 := by
      rw [← hc3 y.1 vb w hZ.1, hvb, map_zero, LinearMap.zero_apply]
    simp only [map_add, LinearMap.add_apply] at e1 e2 ⊢
    rw [hg2 vb hvb]
    linear_combination e1 + e2
  · intro wb hwb
    simp only [shift]
    have hB : D.dB2 *ᵥ (y.2.1 + D.dB1 *ᵥ v) = 0 := hZ'.2.1
    have e1 : D.T3 (D.dA1 *ᵥ u) (y.2.1 + D.dB1 *ᵥ v) wb = 0 := by
      rw [hc2 u _ wb hB, hwb, map_zero]
    have e2 : D.T3 y.1 (D.dB1 *ᵥ v) wb = 0 := by
      rw [hc3 y.1 v wb hZ.1, hwb, map_zero]
    simp only [map_add, LinearMap.add_apply] at e1 e2 ⊢
    rw [← hg3 wb hwb]
    linear_combination e1 + e2


lemma Phi_wd (hcx : D.IsComplex) (hcom : D.Commutes) (y : D.GConfig) (hy : Good D lam y)
    (u u' : Fin D.a1 → F) (v v' : Fin D.b1 → F) (w w' : Fin D.e2 → F)
    (h : shift D y u v w = shift D y u' v' w') : Phi D lam y u v w = Phi D lam y u' v' w' := by
  simp only [shift, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨hu, hv, hw⟩ := h
  have g1 := (Good_shift D lam hcx hcom y 0 v w hy).2.1 (u' - u)
    (by rw [Matrix.mulVec_sub, hu, sub_self])
  have g2 := (Good_shift D lam hcx hcom y 0 0 w hy).2.2.1 (v' - v)
    (by rw [Matrix.mulVec_sub, hv, sub_self])
  have g3 := hy.2.2.2 (w' - w) (by rw [Matrix.mulVec_sub, hw, sub_self])
  simp only [shift, Matrix.mulVec_zero, add_zero, map_sub, LinearMap.sub_apply] at g1 g2 g3
  simp only [Phi]
  rw [← hv, ← hw]
  linear_combination (-1 : F) * g1 - g2 - g3

open scoped Classical in
/-- The code vector attached to a good configuration `y`: supported on `y + B`, with the phases
`(−1)^{Tr Φ}`. -/
noncomputable def fvec (y : D.GConfig) (x : D.GConfig) : ℂ :=
  if h : ∃ t : (Fin D.a1 → F) × (Fin D.b1 → F) × (Fin D.e2 → F), x = shift D y t.1 t.2.1 t.2.2
  then trPhase (Phi D lam y h.choose.1 h.choose.2.1 h.choose.2.2) else 0

lemma fvec_shift (hcx : D.IsComplex) (hcom : D.Commutes) (y : D.GConfig) (hy : Good D lam y)
    (u : Fin D.a1 → F) (v : Fin D.b1 → F) (w : Fin D.e2 → F) :
    fvec D lam y (shift D y u v w) = trPhase (Phi D lam y u v w) := by
  have h : ∃ t : (Fin D.a1 → F) × (Fin D.b1 → F) × (Fin D.e2 → F),
      shift D y u v w = shift D y t.1 t.2.1 t.2.2 := ⟨(u, v, w), rfl⟩
  rw [fvec, dif_pos h, Phi_wd D lam hcx hcom y hy u _ v _ w _ h.choose_spec]

lemma fvec_out (y x : D.GConfig) (h : ∀ u v w, x ≠ shift D y u v w) : fvec D lam y x = 0 := by
  rw [fvec, dif_neg]
  rintro ⟨t, ht⟩
  exact h _ _ _ ht

lemma shift_of_add_tau (y x : D.GConfig) (α : F) (g : Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2)
    (u : Fin D.a1 → F) (v : Fin D.b1 → F) (w : Fin D.e2 → F)
    (h : x + tau D α g = shift D y u v w) : ∃ u' v' w', x = shift D y u' v' w' := by
  rw [add_tau] at h
  rcases g with i | j | k
  · simp only [shift, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨u - α • Pi.single i 1, v, w, ?_⟩
    simp only [shift, Matrix.mulVec_sub]
    ext1
    · linear_combination h1
    ext1
    · exact h2
    · exact h3
  · simp only [shift, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨u, v - α • Pi.single j 1, w, ?_⟩
    simp only [shift, Matrix.mulVec_sub]
    ext1
    · exact h1
    ext1
    · linear_combination h2
    · exact h3
  · simp only [shift, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨u, v, w - α • Pi.single k 1, ?_⟩
    simp only [shift, Matrix.mulVec_sub]
    ext1
    · exact h1
    ext1
    · exact h2
    · linear_combination h3

theorem fvec_mem (hcx : D.IsComplex) (hcom : D.Commutes) (y : D.GConfig) (hy : Good D lam y) :
    fvec D lam y ∈ D.gaugedCode lam := by
  obtain ⟨hc1, hc2, hc3⟩ := hcom
  rw [code_iff]
  refine ⟨?_, ?_⟩
  · intro r x hr
    by_cases hx : ∃ u v w, x = shift D y u v w
    · obtain ⟨u, v, w, rfl⟩ := hx
      exact absurd hr (Zc_not_zc D _ (Zc_shift D hcx y u v w hy.1) r)
    · push Not at hx
      exact fvec_out D lam y x hx
  · intro α g x
    by_cases hx : ∃ u v w, x = shift D y u v w
    · obtain ⟨u, v, w, rfl⟩ := hx
      have hZ' := Zc_shift D hcx y u v w hy.1
      have hE : D.dE3 *ᵥ (y.2.2 + D.dE2 *ᵥ w) = 0 := hZ'.2.2
      have hB : D.dB2 *ᵥ (y.2.1 + D.dB1 *ᵥ v) = 0 := hZ'.2.1
      rcases g with i | j | k
      · have e : shift D y u v w + tau D α (Sum.inl i) =
            shift D y (u + α • Pi.single i 1) v w := by
          rw [add_tau]
          simp only [shift, Matrix.mulVec_add, add_assoc]
        rw [e, fvec_shift D lam hcx ⟨hc1, hc2, hc3⟩ y hy,
          fvec_shift D lam hcx ⟨hc1, hc2, hc3⟩ y hy]
        simp only [ph]
        rw [← trPhase_add]
        congr 1
        simp only [Phi, shift, map_add, LinearMap.add_apply]
        ring
      · have e : shift D y u v w + tau D α (Sum.inr (Sum.inl j)) =
            shift D y u (v + α • Pi.single j 1) w := by
          rw [add_tau]
          simp only [shift, Matrix.mulVec_add, add_assoc]
        rw [e, fvec_shift D lam hcx ⟨hc1, hc2, hc3⟩ y hy,
          fvec_shift D lam hcx ⟨hc1, hc2, hc3⟩ y hy]
        simp only [ph]
        rw [← trPhase_add]
        congr 1
        have h1 := hc1 u (α • Pi.single j 1) _ hE
        simp only [Phi, shift, map_add, LinearMap.add_apply, Matrix.mulVec_add] at h1 ⊢
        linear_combination (-1 : F) * h1
      · have e : shift D y u v w + tau D α (Sum.inr (Sum.inr k)) =
            shift D y u v (w + α • Pi.single k 1) := by
          rw [add_tau]
          simp only [shift, Matrix.mulVec_add, add_assoc]
        rw [e, fvec_shift D lam hcx ⟨hc1, hc2, hc3⟩ y hy,
          fvec_shift D lam hcx ⟨hc1, hc2, hc3⟩ y hy]
        simp only [ph]
        rw [← trPhase_add]
        congr 1
        have h1 := hc2 u _ (α • Pi.single k 1) hB
        have h2 := hc3 y.1 v (α • Pi.single k 1) hy.1.1
        simp only [Phi, shift, map_add, LinearMap.add_apply, Matrix.mulVec_add, map_sub,
          LinearMap.sub_apply] at h1 h2 ⊢
        linear_combination (-1 : F) * h1 - h2
    · push Not at hx
      have hx2 : ∀ u v w, x + tau D α g ≠ shift D y u v w := by
        intro u v w h
        obtain ⟨u', v', w', h'⟩ := shift_of_add_tau D y x α g u v w h
        exact hx u' v' w' h'
      rw [fvec_out D lam y x hx, fvec_out D lam y _ hx2, mul_zero]


lemma shift_zero (y : D.GConfig) : shift D y 0 0 0 = y := by
  simp [shift]

theorem bad_zero (ψ : D.GConfig → ℂ) (hψ : ψ ∈ D.gaugedCode lam) (y : D.GConfig) (hZ : Zc D y)
    (hbad : ¬ Good D lam y) : ψ y = 0 := by
  have key : ∀ (u : Fin D.a1 → F) (v : Fin D.b1 → F) (w : Fin D.e2 → F),
      shift D y u v w = y → trPhase (Phi D lam y u v w) = -1 → ψ y = 0 := by
    intro u v w hs hp
    have h := move_all D lam ψ hψ y u v w
    rw [hs, hp] at h
    have h2 : (2:ℂ) * ψ y = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact h3
  simp only [Good, hZ, true_and, not_and_or, not_forall] at hbad
  rcases hbad with ⟨ub, hub, ht⟩ | ⟨vb, hvb, ht⟩ | ⟨wb, hwb, ht⟩
  · obtain ⟨β, hβ⟩ := trPhase_neg_exists _ ht
    apply key (β • ub) 0 0
    · simp [shift, Matrix.mulVec_smul, hub]
    · rw [← hβ]
      congr 1
      simp [Phi, mul_comm]
  · obtain ⟨β, hβ⟩ := trPhase_neg_exists _ ht
    apply key 0 (β • vb) 0
    · simp [shift, Matrix.mulVec_smul, hvb]
    · rw [← hβ]
      congr 1
      simp [Phi, mul_comm]
  · have ht' : D.T3 y.1 y.2.1 wb - lam wb ≠ 0 := sub_ne_zero.mpr ht
    obtain ⟨β, hβ⟩ := trPhase_neg_exists _ ht'
    apply key 0 0 (β • wb)
    · simp [shift, Matrix.mulVec_smul, hwb]
    · rw [← hβ]
      congr 1
      simp only [Phi, Matrix.mulVec_zero, add_zero, map_zero, LinearMap.zero_apply, zero_add,
        map_smul, smul_eq_mul]
      ring


/-! ## Classes modulo coboundaries -/

/-- The coboundary map `(u, v, w) ↦ (δu, δv, δw)`. -/
noncomputable def βlin : ((Fin D.a1 → F) × (Fin D.b1 → F) × (Fin D.e2 → F)) →ₗ[F] D.GConfig :=
  LinearMap.prodMap (Matrix.toLin' D.dA1)
    (LinearMap.prodMap (Matrix.toLin' D.dB1) (Matrix.toLin' D.dE2))

/-- The coboundary subspace `B`. -/
noncomputable def Bsub : Submodule F D.GConfig := LinearMap.range (βlin D)

lemma mk_eq_iff (x y : D.GConfig) :
    (Submodule.Quotient.mk x : D.GConfig ⧸ Bsub D) = Submodule.Quotient.mk y ↔
      ∃ u v w, x = shift D y u v w := by
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨⟨u, v, w⟩, h⟩
    refine ⟨u, v, w, ?_⟩
    simp only [βlin, LinearMap.prodMap_apply, Matrix.toLin'_apply] at h
    have h1 : D.dA1 *ᵥ u = x.1 - y.1 := by
      have := congrArg Prod.fst h
      simpa using this
    have h2 : D.dB1 *ᵥ v = x.2.1 - y.2.1 := by
      have := congrArg (fun z => z.2.1) h
      simpa using this
    have h3 : D.dE2 *ᵥ w = x.2.2 - y.2.2 := by
      have := congrArg (fun z => z.2.2) h
      simpa using this
    simp only [shift]
    ext1
    · rw [h1]; abel
    ext1
    · rw [h2]; abel
    · rw [h3]; abel
  · rintro ⟨u, v, w, rfl⟩
    refine ⟨(u, v, w), ?_⟩
    simp only [βlin, LinearMap.prodMap_apply, Matrix.toLin'_apply, shift]
    ext1
    · simp
    ext1
    · simp
    · simp

/-- A representative of a class. -/
noncomputable def rep (c : D.GConfig ⧸ Bsub D) : D.GConfig := Quotient.out c

lemma mk_rep (c : D.GConfig ⧸ Bsub D) : Submodule.Quotient.mk (rep D c) = c :=
  Submodule.Quotient.mk_out c

lemma fam_self (hcx : D.IsComplex) (hcom : D.Commutes) (y : D.GConfig) (hy : Good D lam y) :
    fvec D lam y y = 1 := by
  have := fvec_shift D lam hcx hcom y hy 0 0 0
  rw [shift_zero] at this
  rw [this]
  simp [Phi, trPhase_zero]

lemma fam_other (c : D.GConfig ⧸ Bsub D) (x : D.GConfig)
    (h : (Submodule.Quotient.mk x : D.GConfig ⧸ Bsub D) ≠ c) : fvec D lam (rep D c) x = 0 := by
  apply fvec_out
  intro u v w hx
  apply h
  rw [(mk_eq_iff D x (rep D c)).mpr ⟨u, v, w, hx⟩, mk_rep]

instance instFiniteQ : Finite (D.GConfig ⧸ Bsub D) :=
  Finite.of_surjective _ (Submodule.Quotient.mk_surjective (Bsub D))

open scoped Classical in
noncomputable instance instFintypeGood :
    Fintype {c : D.GConfig ⧸ Bsub D // Good D lam (rep D c)} := Fintype.ofFinite _

lemma fam_li (hcx : D.IsComplex) (hcom : D.Commutes) :
    LinearIndependent ℂ (fun c : {c : D.GConfig ⧸ Bsub D // Good D lam (rep D c)} =>
      fvec D lam (rep D c.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  have := congrFun hg (rep D c.1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  rw [Finset.sum_eq_single c] at this
  · rw [fam_self D lam hcx hcom _ c.2, mul_one] at this
    exact this
  · intro c' _ hc'
    rw [fam_other D lam c'.1 (rep D c.1), mul_zero]
    rw [mk_rep]
    intro h
    apply hc'
    exact Subtype.ext h.symm
  · simp

theorem code_eq_span (hcx : D.IsComplex) (hcom : D.Commutes) :
    D.gaugedCode lam = Submodule.span ℂ (Set.range
      (fun c : {c : D.GConfig ⧸ Bsub D // Good D lam (rep D c)} => fvec D lam (rep D c.1))) := by
  apply le_antisymm
  · intro ψ hψ
    have hexp : ψ = ∑ c : {c : D.GConfig ⧸ Bsub D // Good D lam (rep D c)},
        ψ (rep D c.1) • fvec D lam (rep D c.1) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hZx : Zc D x
      · set c₀ := (Submodule.Quotient.mk x : D.GConfig ⧸ Bsub D) with hc₀
        obtain ⟨u, v, w, hx⟩ := (mk_eq_iff D x (rep D c₀)).mp (by rw [mk_rep])
        by_cases hg : Good D lam (rep D c₀)
        · rw [Finset.sum_eq_single ⟨c₀, hg⟩]
          · rw [hx, move_all D lam ψ hψ, fvec_shift D lam hcx hcom _ hg]
            ring
          · intro c' _ hc'
            rw [fam_other D lam c'.1 x, mul_zero]
            intro h
            apply hc'
            exact Subtype.ext h.symm
          · simp
        · obtain ⟨u', v', w', hy⟩ := (mk_eq_iff D (rep D c₀) x).mp (by rw [mk_rep])
          have hZy : Zc D (rep D c₀) := by
            rw [hy]
            exact Zc_shift D hcx x u' v' w' hZx
          have hψy := bad_zero D lam ψ hψ _ hZy hg
          rw [hx, move_all D lam ψ hψ, hψy, mul_zero, ← hx]
          symm
          apply Finset.sum_eq_zero
          intro c' _
          rw [fam_other D lam c'.1 x, mul_zero]
          intro h
          apply hg
          have : c'.1 = c₀ := h.symm
          rw [← this]
          exact c'.2
      · obtain ⟨r, hr⟩ := not_Zc_zc D x hZx
        have hψx := ((code_iff D lam ψ).mp hψ).1 r x hr
        rw [hψx]
        symm
        apply Finset.sum_eq_zero
        intro c _
        rw [fvec_out D lam _ x, mul_zero]
        intro u v w hx
        apply hZx
        rw [hx]
        exact Zc_shift D hcx _ u v w c.2.1
    rw [hexp]
    exact Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact fvec_mem D lam hcx hcom _ c.2

theorem finrank_code (hcx : D.IsComplex) (hcom : D.Commutes) :
    Module.finrank ℂ (D.gaugedCode lam) =
      Fintype.card {c : D.GConfig ⧸ Bsub D // Good D lam (rep D c)} := by
  rw [code_eq_span D lam hcx hcom, finrank_span_eq_card (fam_li D lam hcx hcom)]


theorem part1 :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
      (D : GaugingData F) (p : ℕ)
      (ρA1 : (Fin D.a1 → F) ≃ₗ[F] (Fin D.a1 → F)) (ρA2 : (Fin D.a2 → F) ≃ₗ[F] (Fin D.a2 → F))
      (ρA3 : (Fin D.a3 → F) ≃ₗ[F] (Fin D.a3 → F))
      (ρB1 : (Fin D.b1 → F) ≃ₗ[F] (Fin D.b1 → F)) (ρB2 : (Fin D.b2 → F) ≃ₗ[F] (Fin D.b2 → F))
      (ρB3 : (Fin D.b3 → F) ≃ₗ[F] (Fin D.b3 → F))
      (a₀ : Fin D.a2 → F) (b₀ : Fin D.b2 → F) (w₀ : Fin D.e2 → F),
      D.IsComplex → D.Commutes → p.Prime →
      (∀ x, D.dA1 *ᵥ ρA1 x = ρA2 (D.dA1 *ᵥ x)) → (∀ x, D.dA2 *ᵥ ρA2 x = ρA3 (D.dA2 *ᵥ x)) →
      (∀ x, D.dB1 *ᵥ ρB1 x = ρB2 (D.dB1 *ᵥ x)) → (∀ x, D.dB2 *ᵥ ρB2 x = ρB3 (D.dB2 *ᵥ x)) →
      (∀ x, (ρA2 ^ p) x = x) → (∀ x, (ρB2 ^ p) x = x) →
      (∀ u b e, D.dA1 *ᵥ u = 0 → D.dB2 *ᵥ b = 0 → D.dE3 *ᵥ e = 0 →
        D.T1 (ρA1 u) (ρB2 b) e = D.T1 u b e) →
      (∀ a v e, D.dA2 *ᵥ a = 0 → D.dB1 *ᵥ v = 0 → D.dE3 *ᵥ e = 0 →
        D.T2 (ρA2 a) (ρB1 v) e = D.T2 a v e) →
      (∀ a b w, D.dA2 *ᵥ a = 0 → D.dB2 *ᵥ b = 0 → D.dE2 *ᵥ w = 0 →
        D.T3 (ρA2 a) (ρB2 b) w = D.T3 a b w) →
      D.dA2 *ᵥ a₀ = 0 → D.dB2 *ᵥ b₀ = 0 → D.dE2 *ᵥ w₀ = 0 → D.T3 a₀ b₀ w₀ ≠ 0 →
      (∀ b, D.dB2 *ᵥ b = 0 → (∃ y, D.dB1 *ᵥ y = ρB2 b - b) →
        ∀ a w, D.dA2 *ᵥ a = 0 → D.dE2 *ᵥ w = 0 → D.T3 a b w = 0) →
      0 < Module.finrank ℂ (D.gaugedCode (D.T3 a₀ b₀)) ∧
        p ∣ Module.finrank ℂ (D.gaugedCode (D.T3 a₀ b₀)) := by
  intro F _ _ _ _ D p ρA1 ρA2 ρA3 ρB1 ρB2 ρB3 a₀ b₀ w₀ hcx hcom hp hA1 hA2 hB1 hB2 hρA hρB
    hT1 hT2 hT3 ha₀ hb₀ hw₀ hne hfix
  classical
  set lam := D.T3 a₀ b₀ with hlam
  rw [finrank_code D lam hcx hcom]
  set ρlin : D.GConfig →ₗ[F] D.GConfig :=
    LinearMap.prodMap ρA2.toLinearMap (LinearMap.prodMap ρB2.toLinearMap LinearMap.id) with hρlin
  have hρlin_apply : ∀ y : D.GConfig, ρlin y = (ρA2 y.1, ρB2 y.2.1, y.2.2) := fun y => rfl
  have hρBle : Bsub D ≤ (Bsub D).comap ρlin := by
    rintro x ⟨⟨u, v, w⟩, rfl⟩
    refine ⟨(ρA1 u, ρB1 v, w), ?_⟩
    rw [hρlin_apply]
    simp only [βlin, LinearMap.prodMap_apply, Matrix.toLin'_apply, hA1, hB1]
  set ρQ := (Bsub D).mapQ (Bsub D) ρlin hρBle with hρQ
  have hρQmk : ∀ x, ρQ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρlin x) :=
    fun x => rfl
  have hGρ : ∀ y, Good D lam y → Good D lam (ρlin y) := by
    rintro y ⟨⟨hz1, hz2, hz3⟩, hg1, hg2, hg3⟩
    rw [hρlin_apply]
    refine ⟨⟨?_, ?_, hz3⟩, ?_, ?_, ?_⟩
    · show D.dA2 *ᵥ ρA2 y.1 = 0
      rw [hA2, hz1, map_zero]
    · show D.dB2 *ᵥ ρB2 y.2.1 = 0
      rw [hB2, hz2, map_zero]
    · intro u hu
      show D.T1 u (ρB2 y.2.1) y.2.2 = 0
      have hu' : D.dA1 *ᵥ ρA1.symm u = 0 := by
        apply ρA2.injective
        rw [← hA1, LinearEquiv.apply_symm_apply, hu, map_zero]
      have := hT1 (ρA1.symm u) y.2.1 y.2.2 hu' hz2 hz3
      rw [LinearEquiv.apply_symm_apply] at this
      rw [this, hg1 _ hu']
    · intro v hv
      show D.T2 (ρA2 y.1) v y.2.2 = 0
      have hv' : D.dB1 *ᵥ ρB1.symm v = 0 := by
        apply ρB2.injective
        rw [← hB1, LinearEquiv.apply_symm_apply, hv, map_zero]
      have := hT2 y.1 (ρB1.symm v) y.2.2 hz1 hv' hz3
      rw [LinearEquiv.apply_symm_apply] at this
      rw [this, hg2 _ hv']
    · intro w hw
      show D.T3 (ρA2 y.1) (ρB2 y.2.1) w = lam w
      rw [hT3 y.1 y.2.1 w hz1 hz2 hw, hg3 w hw]
  have hGB : ∀ x y, (Submodule.Quotient.mk x : D.GConfig ⧸ Bsub D) =
      Submodule.Quotient.mk y → Good D lam y → Good D lam x := by
    intro x y h hy
    obtain ⟨u, v, w, rfl⟩ := (mk_eq_iff D x y).mp h
    exact Good_shift D lam hcx hcom y u v w hy
  let f : Function.End {c : D.GConfig ⧸ Bsub D // Good D lam (rep D c)} := fun c =>
    ⟨ρQ c.1, by
      have h1 : Good D lam (ρlin (rep D c.1)) := hGρ _ c.2
      apply hGB (rep D (ρQ c.1)) (ρlin (rep D c.1)) _ h1
      rw [mk_rep, ← hρQmk, mk_rep]⟩
  have hρlin_pow : ∀ n (x : D.GConfig), ρlin^[n] x = ((ρA2 ^ n) x.1, (ρB2 ^ n) x.2.1, x.2.2) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, hρlin_apply, pow_succ', pow_succ']
      rfl
  have hρQ_pow : ∀ n (x : D.GConfig), ρQ^[n] (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ρlin^[n] x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, hρQmk, ← Function.iterate_succ_apply' ρlin]
  have hf_iter : ∀ n c, (f^[n] c).1 = ρQ^[n] c.1 := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      show ρQ (f^[n] c).1 = _
      rw [ih]
  have hfp : f ^ p ^ 1 = 1 := by
    rw [pow_one]
    have hc : ((f ^ p : Function.End _) : _ → _) = f^[p] :=
      hom_coe_pow (fun g : Function.End _ ↦ g) rfl (fun g h ↦ rfl) f p
    funext c
    show (f ^ p) c = c
    rw [show (f ^ p) c = f^[p] c from congrFun hc c]
    apply Subtype.ext
    rw [hf_iter, ← mk_rep D c.1, hρQ_pow, hρlin_pow, hρA, hρB]
  have hnofix : ∀ c, f c ≠ c := by
    intro c hc
    have h1 : ρQ c.1 = c.1 := congrArg Subtype.val hc
    have h2 : (Submodule.Quotient.mk (ρlin (rep D c.1)) : D.GConfig ⧸ Bsub D) =
        Submodule.Quotient.mk (rep D c.1) := by
      rw [← hρQmk, mk_rep, h1]
    obtain ⟨u, v, w, hyw⟩ := (mk_eq_iff D _ _).mp h2
    have hb : D.dB1 *ᵥ v = ρB2 (rep D c.1).2.1 - (rep D c.1).2.1 := by
      have := congrArg (fun z => z.2.1) hyw
      simp only [hρlin_apply, shift] at this
      rw [this]
      abel
    have hgood := c.2
    have h3 := hfix (rep D c.1).2.1 hgood.1.2.1 ⟨v, hb⟩ (rep D c.1).1 w₀ hgood.1.1 hw₀
    have h4 := hgood.2.2.2 w₀ hw₀
    rw [h3] at h4
    exact hne h4.symm
  have := Fact.mk hp
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := p) (n := 1) hfp
  have hfix0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨c, hc⟩
    exact hnofix c hc
  rw [hfix0] at hmod
  refine ⟨?_, Nat.modEq_zero_iff_dvd.mp hmod⟩
  have hgood0 : Good D lam (a₀, b₀, 0) := by
    refine ⟨⟨ha₀, hb₀, Matrix.mulVec_zero _⟩, ?_, ?_, ?_⟩
    · intro u _
      show D.T1 u b₀ 0 = 0
      exact map_zero _
    · intro v _
      show D.T2 a₀ v 0 = 0
      exact map_zero _
    · intro w _
      rfl
  have hc0 : Good D lam (rep D (Submodule.Quotient.mk (a₀, b₀, 0))) := by
    apply hGB _ (a₀, b₀, 0) _ hgood0
    rw [mk_rep]
  exact Fintype.card_pos_iff.mpr ⟨⟨_, hc0⟩⟩

end W77G

end P1

open Matrix

open NLTMGauged

theorem solution :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
      (D : GaugingData F) (p : ℕ)
      (ρA1 : (Fin D.a1 → F) ≃ₗ[F] (Fin D.a1 → F)) (ρA2 : (Fin D.a2 → F) ≃ₗ[F] (Fin D.a2 → F))
      (ρA3 : (Fin D.a3 → F) ≃ₗ[F] (Fin D.a3 → F))
      (ρB1 : (Fin D.b1 → F) ≃ₗ[F] (Fin D.b1 → F)) (ρB2 : (Fin D.b2 → F) ≃ₗ[F] (Fin D.b2 → F))
      (ρB3 : (Fin D.b3 → F) ≃ₗ[F] (Fin D.b3 → F))
      (a₀ : Fin D.a2 → F) (b₀ : Fin D.b2 → F) (w₀ : Fin D.e2 → F),
      D.IsComplex → D.Commutes → p.Prime →
      -- `ρ` is a chain map on the blocks `A` and `B`
      (∀ x, D.dA1 *ᵥ ρA1 x = ρA2 (D.dA1 *ᵥ x)) → (∀ x, D.dA2 *ᵥ ρA2 x = ρA3 (D.dA2 *ᵥ x)) →
      (∀ x, D.dB1 *ᵥ ρB1 x = ρB2 (D.dB1 *ᵥ x)) → (∀ x, D.dB2 *ᵥ ρB2 x = ρB3 (D.dB2 *ᵥ x)) →
      -- `ρ` has order dividing `p` in degree `2`
      (∀ x, (ρA2 ^ p) x = x) → (∀ x, (ρB2 ^ p) x = x) →
      -- invariance of the forms on cocycles (Eq. (115))
      (∀ u b e, D.dA1 *ᵥ u = 0 → D.dB2 *ᵥ b = 0 → D.dE3 *ᵥ e = 0 →
        D.T1 (ρA1 u) (ρB2 b) e = D.T1 u b e) →
      (∀ a v e, D.dA2 *ᵥ a = 0 → D.dB1 *ᵥ v = 0 → D.dE3 *ᵥ e = 0 →
        D.T2 (ρA2 a) (ρB1 v) e = D.T2 a v e) →
      (∀ a b w, D.dA2 *ᵥ a = 0 → D.dB2 *ᵥ b = 0 → D.dE2 *ᵥ w = 0 →
        D.T3 (ρA2 a) (ρB2 b) w = D.T3 a b w) →
      -- the base point and the functional `λ = Ĩ(a₀, b₀, ·)`
      D.dA2 *ᵥ a₀ = 0 → D.dB2 *ᵥ b₀ = 0 → D.dE2 *ᵥ w₀ = 0 → D.T3 a₀ b₀ w₀ ≠ 0 →
      -- `ρ`-fixed classes of `B` pair trivially
      (∀ b, D.dB2 *ᵥ b = 0 → (∃ y, D.dB1 *ᵥ y = ρB2 b - b) →
        ∀ a w, D.dA2 *ᵥ a = 0 → D.dE2 *ᵥ w = 0 → D.T3 a b w = 0) →
      0 < Module.finrank ℂ (D.gaugedCode (D.T3 a₀ b₀)) ∧
        p ∣ Module.finrank ℂ (D.gaugedCode (D.T3 a₀ b₀))) ∧
    (∀ h ν p : ℕ, 1 ≤ h → 2 ≤ ν → p.Prime → p ∣ (2 ^ h) ^ (2 * ν) - 1 →
      (∀ k, 1 ≤ k → k < 2 * ν → ¬ p ∣ (2 ^ h) ^ k - 1) →
      2 * ν + 1 ≤ p ∧ p ∣ ((2 ^ h) ^ (2 * ν) - 1) / (2 ^ h + 1)) ∧
    (∀ h : ℕ, 1 ≤ h → ∃ ν₀ : ℕ, ∀ ν, ν₀ ≤ ν → ∃ p : ℕ, p.Prime ∧ p ∣ (2 ^ h) ^ (2 * ν) - 1 ∧
      ∀ k, 1 ≤ k → k < 2 * ν → ¬ p ∣ (2 ^ h) ^ k - 1) :=
  ⟨W77G.part1, W77L11.part2, W77L11.part3⟩
