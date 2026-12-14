-- Prove2me | solution 1 for RectangleArgument.exists_logDeriv_divisor_decomposition_and_boundaryIntegral_eq_zero_imported
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:08:11.449413+00:00
-- url     : https://prove2.me/submissions/36e721a2-f143-409e-9bd8-09d535d82887

import Mathlib
import Definitions.hex_cd.hex_fa.Def_RectangleArgument_Defs


/-!
# Corrected D40, in its coprime-to-30 von Mangoldt form

This file is new work for the prime-endings route. It stays in the
absolute-convergence half-plane `1 < s.re`; no continuation or zero-free assertion
is made.
-/

open Complex DirichletCharacter ArithmeticFunction Topology

namespace CorrectedD40

/-- The prime factors occurring in the wheel modulus. -/
theorem primeFactors_thirty : (30 : ℕ).primeFactors = {2, 3, 5} := by
  rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num,
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  rfl

/-- The principal (imprimitive) character modulo 30 is precisely the coprimality
indicator. -/
theorem one_char30_apply (n : ℕ) :
    (1 : DirichletCharacter ℂ 30) n = if n.Coprime 30 then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n 30).mpr h)
  · exact MulCharClass.map_nonunit _
      (fun hu => h ((ZMod.isUnit_iff_coprime n 30).mp hu))

/-- The three removed Euler factors, with their product kept in a fixed order. -/
noncomputable def euler30 (s : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) *
    (1 - (5 : ℂ) ^ (-s)) * riemannZeta s

/-- The Dirichlet series of the coprime-to-30 indicator is zeta with precisely
its 2, 3 and 5 Euler factors removed. -/
theorem coprime30_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun (n : ℕ) => if n.Coprime 30 then (1 : ℂ) else 0) s = euler30 s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [LSeries_congr (fun {n} _ => (one_char30_apply n).symm) s,
    ← LFunction_eq_LSeries _ hs, ← LFunctionTrivChar,
    LFunctionTrivChar_eq_mul_riemannZeta hs1, primeFactors_thirty]
  simp [euler30, Finset.prod_insert, mul_assoc]

/-- Exact logarithmic-derivative form of corrected D40. -/
theorem coprime30_vonMangoldt_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun (n : ℕ) => if n.Coprime 30 then (Λ n : ℂ) else 0) s =
      -deriv euler30 s / euler30 s := by
  have h := LSeries_twist_vonMangoldt_eq
    (1 : DirichletCharacter ℂ 30) hs
  have hcongr :
      LSeries (fun (n : ℕ) => if n.Coprime 30 then (Λ n : ℂ) else 0) s =
        LSeries ((fun (n : ℕ) => (1 : DirichletCharacter ℂ 30) n) * (fun (n : ℕ) => (Λ n : ℂ))) s := by
    apply LSeries_congr
    intro n hn
    simp [one_char30_apply]
  rw [hcongr, h]
  have hfun : (fun z : ℂ => LSeries (fun (n : ℕ) => (1 : DirichletCharacter ℂ 30) n) z) =ᶠ[𝓝 s]
      fun z => LSeries (fun (n : ℕ) => if n.Coprime 30 then (1 : ℂ) else 0) z := by
    filter_upwards with z
    exact LSeries_congr (fun {n} _ => one_char30_apply n) z
  have hderiv : deriv (LSeries (fun (n : ℕ) => (1 : DirichletCharacter ℂ 30) n)) s =
      deriv euler30 s := by
    rw [hfun.deriv_eq]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact coprime30_series hz
  have hvalue : LSeries (fun (n : ℕ) => (1 : DirichletCharacter ℂ 30) n) s = euler30 s := by
    rw [LSeries_congr (fun {n} _ => one_char30_apply n) s]
    exact coprime30_series hs
  rw [hderiv, hvalue]

/-- Nonvanishing of an Euler factor in the absolute-convergence half-plane. -/
theorem one_sub_natCast_cpow_neg_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 1 < s.re) : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have hnorm := norm_prime_cpow_le_one_half ⟨p, hp⟩ hs
  have hq : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  rw [hq, norm_one] at hnorm
  norm_num at hnorm

/-- The derivative of `1 - p^(-z)` at `s`. -/
theorem hasDerivAt_one_sub_natCast_cpow_neg (p : ℕ) (hp : p.Prime) (s : ℂ) :
    HasDerivAt (fun z : ℂ => 1 - (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log p) s := by
  have h := ((hasDerivAt_neg' s).const_cpow
    (c := (p : ℂ)) (Or.inl (by exact_mod_cast hp.ne_zero))).const_sub 1
  simpa only [neg_neg, mul_neg, mul_one] using h

/-- Rewriting a correction denominator using negative rather than positive
complex powers.  All denominator nonvanishing is explicit. -/
theorem correction_eq {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    (Real.log p : ℂ) / ((p : ℂ) ^ s - 1) =
      (p : ℂ) ^ (-s) * Complex.log p / (1 - (p : ℂ) ^ (-s)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp0)
  have hq : (p : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp0)
  have hA := one_sub_natCast_cpow_neg_ne_zero hp hs
  rw [Complex.ofReal_log (Nat.cast_nonneg p)]
  simp only [ofReal_natCast]
  rw [show (p : ℂ) ^ (-s) = ((p : ℂ) ^ s)⁻¹ from Complex.cpow_neg _ _]
  have hx1 : (p : ℂ) ^ s ≠ 1 := by
    intro h
    apply hA
    rw [Complex.cpow_neg, h, inv_one, sub_self]
  field_simp

/-- **Corrected D40.**  The coprime-to-30 restriction removes all three Euler
factors at 2, 3 and 5, and no others. -/
theorem D40 {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun (n : ℕ) => if n.Coprime 30 then (Λ n : ℂ) else 0) s =
      -deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1)) := by
  rw [coprime30_vonMangoldt_logDeriv hs]
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have h2 := hasDerivAt_one_sub_natCast_cpow_neg 2 Nat.prime_two s
  have h3 := hasDerivAt_one_sub_natCast_cpow_neg 3 (by norm_num) s
  have h5 := hasDerivAt_one_sub_natCast_cpow_neg 5 (by norm_num) s
  have hz := (differentiableAt_riemannZeta hs1).hasDerivAt
  have hprod := ((h2.fun_mul h3).fun_mul h5).fun_mul hz
  have hd : deriv euler30 s =
      (((((2 : ℂ) ^ (-s) * Complex.log 2) * (1 - (3 : ℂ) ^ (-s)) +
          (1 - (2 : ℂ) ^ (-s)) * ((3 : ℂ) ^ (-s) * Complex.log 3)) *
            (1 - (5 : ℂ) ^ (-s)) +
          (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) *
            ((5 : ℂ) ^ (-s) * Complex.log 5)) * riemannZeta s +
        (1 - (2 : ℂ) ^ (-s)) * (1 - (3 : ℂ) ^ (-s)) *
          (1 - (5 : ℂ) ^ (-s)) * deriv riemannZeta s) := by
    change deriv (fun z : ℂ =>
      (1 - (2 : ℂ) ^ (-z)) * (1 - (3 : ℂ) ^ (-z)) *
        (1 - (5 : ℂ) ^ (-z)) * riemannZeta z) s = _
    simpa only [Nat.cast_ofNat] using hprod.deriv
  have hc2 : (Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) =
      (2 : ℂ) ^ (-s) * Complex.log 2 / (1 - (2 : ℂ) ^ (-s)) := by
    simpa only [Nat.cast_ofNat] using correction_eq Nat.prime_two hs
  have hc3 : (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) =
      (3 : ℂ) ^ (-s) * Complex.log 3 / (1 - (3 : ℂ) ^ (-s)) := by
    simpa only [Nat.cast_ofNat] using correction_eq (by norm_num : Nat.Prime 3) hs
  have hc5 : (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1) =
      (5 : ℂ) ^ (-s) * Complex.log 5 / (1 - (5 : ℂ) ^ (-s)) := by
    simpa only [Nat.cast_ofNat] using correction_eq (by norm_num : Nat.Prime 5) hs
  rw [hd, hc2, hc3, hc5]
  have hn2 := one_sub_natCast_cpow_neg_ne_zero Nat.prime_two hs
  have hn3 := one_sub_natCast_cpow_neg_ne_zero (by norm_num : Nat.Prime 3) hs
  have hn5 := one_sub_natCast_cpow_neg_ne_zero (by norm_num : Nat.Prime 5) hs
  have hn0 := riemannZeta_ne_zero_of_one_lt_re hs
  norm_num only [Nat.cast_ofNat] at hn2 hn3 hn5
  simp only [euler30]
  field_simp [hn2, hn3, hn5, hn0]
  ring

end CorrectedD40

#check @CorrectedD40.D40
#print axioms CorrectedD40.primeFactors_thirty
#print axioms CorrectedD40.one_char30_apply
#print axioms CorrectedD40.coprime30_series
#print axioms CorrectedD40.coprime30_vonMangoldt_logDeriv
#print axioms CorrectedD40.one_sub_natCast_cpow_neg_ne_zero
#print axioms CorrectedD40.hasDerivAt_one_sub_natCast_cpow_neg
#print axioms CorrectedD40.correction_eq
#print axioms CorrectedD40.D40

/-!
# Prime-local Lambert series and the coprime-to-30 von Mangoldt series

This file is independent of `riemannZeta` and its derivative. It proves a
prime-power reindexing directly from `LSeriesSummable` and Mathlib's
prime-power equivalence.
-/

open Complex ArithmeticFunction DirichletCharacter

namespace PrimeLocal

/-- The von Mangoldt coefficients whose indices are coprime to `30`. -/
noncomputable def coprime30Lambda (n : ℕ) : ℂ :=
  if n.Coprime 30 then (Λ n : ℂ) else 0

/-- One term of the Lambert series at a prime, including the coprimality test. -/
noncomputable def acceptedLocalTerm (p : Nat.Primes) (s : ℂ) : ℂ :=
  if (p : ℕ).Coprime 30 then (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0

lemma one_char_apply (N n : ℕ) :
    (1 : DirichletCharacter ℂ N) n = if n.Coprime N then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  · exact MulCharClass.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n N).mp hu))

lemma coprime30Lambda_zero : coprime30Lambda 0 = 0 := by
  simp [coprime30Lambda, Nat.Coprime]

/-- L-series summability for the restricted coefficients, with no separate
convergence hypothesis hidden in the statement. -/
lemma summable_coprime30Lambda {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable coprime30Lambda s := by
  rw [LSeriesSummable_congr s (fun {n} _ => ?_)]
  · exact LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 30) hs
  · simp [one_char_apply, coprime30Lambda]

lemma support_coprime30Lambda_term (s : ℂ) :
    Function.support (LSeries.term coprime30Lambda s) ⊆ {n | IsPrimePow n} := by
  intro n hn
  rw [Function.mem_support, LSeries.term_def] at hn
  by_contra hnp
  apply hn
  have hn0 : n ≠ 0 := by
    intro hn0
    subst n
    exact hn (by simp)
  rw [if_neg hn0]
  have hz : (Λ n : ℝ) = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  have hzC : (Λ n : ℂ) = 0 := by exact_mod_cast hz
  simp [coprime30Lambda, hzC]

/-- The local geometric ratio has norm below one throughout the right half-plane. -/
lemma norm_prime_neg_cpow_lt_one (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos (mod_cast p.prop.pos), neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.prop.one_lt) (by linarith)

/-- Absolute convergence of the local prime-power expansion for `Re s > 0`. -/
lemma summable_prime_powers (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ => (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1))) := by
  have hx := norm_prime_neg_cpow_lt_one p hs
  have hg := (summable_geometric_of_norm_lt_one hx).mul_left
    ((p : ℂ).log * (p : ℂ) ^ (-s))
  simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hg

/-- The closed prime-local Lambert factor, valid for every `Re s > 0`. -/
theorem prime_local_expansion (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    (∑' k : ℕ, (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1))) =
      (p : ℂ).log / ((p : ℂ) ^ s - 1) := by
  have hx := norm_prime_neg_cpow_lt_one p hs
  have hg : (∑' k : ℕ, ((p : ℂ) ^ (-s)) ^ (k + 1)) =
      (p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-s))⁻¹ := by
    calc
      _ = (p : ℂ) ^ (-s) * ∑' k : ℕ, ((p : ℂ) ^ (-s)) ^ k := by
        simpa only [pow_succ'] using (tsum_mul_left (a := (p : ℂ) ^ (-s))
          (f := fun k : ℕ => ((p : ℂ) ^ (-s)) ^ k))
      _ = _ := by rw [tsum_geometric_of_norm_lt_one hx]
  rw [show (∑' k : ℕ, (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1))) =
      (p : ℂ).log * ∑' k : ℕ, (((p : ℂ) ^ (-s)) ^ (k + 1)) by
        exact (tsum_mul_left (a := (p : ℂ).log)
          (f := fun k : ℕ => ((p : ℂ) ^ (-s)) ^ (k + 1)))]
  rw [hg, Complex.cpow_neg]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.pos.ne'
  have hne : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
  field_simp [hp, hne]

/-- The local prime-power series has the stated Lambert factor as its sum. -/
theorem hasSum_prime_powers (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ => (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1)))
      ((p : ℂ).log / ((p : ℂ) ^ s - 1)) := by
  rw [← prime_local_expansion p hs]
  exact (summable_prime_powers p hs).hasSum

/-- Evaluation of one restricted L-series term on a positive prime power. -/
lemma coprime30Lambda_primePow (p : Nat.Primes) (k : ℕ) (s : ℂ) :
    LSeries.term coprime30Lambda s (p ^ (k + 1)) =
      if (p : ℕ).Coprime 30 then
        (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1)) else 0 := by
  have hne : (p : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) p.prop.ne_zero
  rw [LSeries.term_def, if_neg hne]
  by_cases hcop : (p : ℕ).Coprime 30
  · have hp' : (p ^ (k + 1) : ℕ).Coprime 30 := Nat.Coprime.pow_left _ hcop
    rw [coprime30Lambda, if_pos hp', if_pos hcop]
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero k), vonMangoldt_apply_prime p.prop]
    rw [Complex.ofReal_log (Nat.cast_nonneg (p : ℕ))]
    have hpow : (((p : ℂ) ^ (k + 1)) ^ s) = ((p : ℂ) ^ s) ^ (k + 1) :=
      (natCast_cpow_natCast_mul (p : ℕ) (k + 1) s).symm.trans
        (Complex.cpow_nat_mul (p : ℂ) (k + 1) s)
    rw [div_eq_mul_inv, Nat.cast_pow, hpow, ← inv_pow, ← Complex.cpow_neg]
    simp only [ofReal_natCast]
  · have hp' : ¬ (p ^ (k + 1) : ℕ).Coprime 30 := by
      intro h
      exact hcop ((Nat.coprime_pow_left_iff (Nat.succ_pos k) _ _).mp h)
    simp [coprime30Lambda, hp', hcop]

/-- The corrected coprime-to-30 von Mangoldt L-series is exactly the sum of
accepted-prime Lambert factors. The proof uses absolute convergence and the
canonical equivalence between prime powers and `(p,k)` with exponent `k+1`. -/
theorem coprime30_LSeries_eq_prime_local {s : ℂ} (hs : 1 < s.re) :
    LSeries coprime30Lambda s = ∑' p : Nat.Primes, acceptedLocalTerm p s := by
  rw [LSeries]
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers
    (summable_coprime30Lambda hs) (support_coprime30Lambda_term s)]
  apply tsum_congr
  intro p
  rw [show (∑' k : ℕ, LSeries.term coprime30Lambda s (p ^ (k + 1))) =
      ∑' k : ℕ, if (p : ℕ).Coprime 30 then
        (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1)) else 0 by
    apply tsum_congr
    intro k
    exact coprime30Lambda_primePow p k s]
  by_cases hcop : (p : ℕ).Coprime 30
  · simp only [acceptedLocalTerm, if_pos hcop]
    exact prime_local_expansion p (by linarith)
  · simp [acceptedLocalTerm, hcop]

/-- The accepted prime-local terms are summable, not merely equal as
possibly-nonconvergent `tsum` expressions. -/
theorem summable_acceptedLocalTerm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => acceptedLocalTerm p s) := by
  have hf : Summable (LSeries.term coprime30Lambda s) := summable_coprime30Lambda hs
  have hsub : Summable (fun n : {n : ℕ // IsPrimePow n} =>
      LSeries.term coprime30Lambda s n) := hf.subtype _
  have hpair₀ : Summable ((fun n : {n : ℕ // IsPrimePow n} =>
      LSeries.term coprime30Lambda s n) ∘ Nat.Primes.prodNatEquiv) :=
    Nat.Primes.prodNatEquiv.summable_iff.mpr hsub
  have hpair : Summable (fun pk : Nat.Primes × ℕ =>
      LSeries.term coprime30Lambda s (pk.1 ^ (pk.2 + 1))) := by
    have heq : ((fun n : {n : ℕ // IsPrimePow n} =>
        LSeries.term coprime30Lambda s n) ∘ Nat.Primes.prodNatEquiv) =
        (fun pk : Nat.Primes × ℕ =>
          LSeries.term coprime30Lambda s (pk.1 ^ (pk.2 + 1))) := by
      funext pk
      rcases pk with ⟨p, k⟩
      simp only [Function.comp_def, Nat.Primes.prodNatEquiv_apply]
    rw [← heq]
    exact hpair₀
  apply hpair.prod.congr
  intro p
  rw [show (∑' k : ℕ, LSeries.term coprime30Lambda s (p ^ (k + 1))) =
      ∑' k : ℕ, if (p : ℕ).Coprime 30 then
        (p : ℂ).log * (((p : ℂ) ^ (-s)) ^ (k + 1)) else 0 by
    apply tsum_congr
    intro k
    exact coprime30Lambda_primePow p k s]
  by_cases hcop : (p : ℕ).Coprime 30
  · simp only [acceptedLocalTerm, if_pos hcop]
    exact prime_local_expansion p (by linarith)
  · simp [acceptedLocalTerm, hcop]

/-- A prime is coprime to `30` exactly when it is larger than `5`. -/
lemma prime_coprime30_iff (p : ℕ) (hp : p.Prime) : p.Coprime 30 ↔ 5 < p := by
  constructor
  · intro hc
    by_contra h
    have hle : p ≤ 5 := Nat.le_of_not_gt h
    have hp2 : 2 ≤ p := hp.two_le
    have hp5 : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases hp5 with rfl | rfl | rfl | rfl
    · norm_num [Nat.Coprime] at hc
    · norm_num [Nat.Coprime] at hc
    · norm_num at hp
    · norm_num [Nat.Coprime] at hc
  · intro h5
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have hd' : p ∣ 2 * (3 * 5) := by
      simpa only [show 2 * (3 * 5) = 30 by norm_num] using hd
    rcases hp.dvd_mul.mp hd' with h2 | h35
    · have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2
      omega
    · rcases hp.dvd_mul.mp h35 with h3 | h5'
      · have heq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3
        omega
      · have heq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5'
        omega

/-- The same identity with the actual accepted-prime condition `5 < p`. -/
theorem coprime30_LSeries_eq_accepted_primes {s : ℂ} (hs : 1 < s.re) :
    LSeries coprime30Lambda s =
      ∑' p : Nat.Primes, if 5 < (p : ℕ) then
        (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0 := by
  rw [coprime30_LSeries_eq_prime_local hs]
  apply tsum_congr
  intro p
  simp only [acceptedLocalTerm, prime_coprime30_iff (p : ℕ) p.prop]

/-- Absolute summability in the elementary real-norm formulation. -/
theorem summable_norm_accepted_primes {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => ‖if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0‖) := by
  apply (summable_acceptedLocalTerm hs).norm.congr
  intro p
  simp only [acceptedLocalTerm, prime_coprime30_iff (p : ℕ) p.prop]

/-- The prime-base expansion with the actual accepted-prime predicate, oriented
from the prime sum to the restricted von Mangoldt L-series. -/
theorem accepted_primes_eq_coprime30_LSeries {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) = LSeries coprime30Lambda s :=
  (coprime30_LSeries_eq_accepted_primes hs).symm

/-- Fully unfolded version of the corrected coefficient function. -/
theorem accepted_primes_eq_corrected_LSeries {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) =
      LSeries (fun n => if n.Coprime 30 then (Λ n : ℂ) else 0) s := by
  change (∑' p : Nat.Primes, if 5 < (p : ℕ) then
    (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) = LSeries coprime30Lambda s
  exact accepted_primes_eq_coprime30_LSeries hs

example (s : ℂ) : acceptedLocalTerm ⟨2, by norm_num⟩ s = 0 := by
  norm_num [acceptedLocalTerm, Nat.Coprime]
example (s : ℂ) : acceptedLocalTerm ⟨3, by norm_num⟩ s = 0 := by
  norm_num [acceptedLocalTerm, Nat.Coprime]
example (s : ℂ) : acceptedLocalTerm ⟨5, by norm_num⟩ s = 0 := by
  norm_num [acceptedLocalTerm, Nat.Coprime]

/-- The explicit accepted-prime family is summable. -/
theorem summable_accepted_primes {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) :=
  summable_norm_iff.mp (summable_norm_accepted_primes hs)

/-- The accepted primes feed a genuinely convergent generating function whose
sum is the corrected coprime-to-30 von Mangoldt L-series. -/
theorem hasSum_accepted_primes {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0)
      (LSeries (fun n => if n.Coprime 30 then (Λ n : ℂ) else 0) s) := by
  rw [← accepted_primes_eq_corrected_LSeries hs]
  exact (summable_accepted_primes hs).hasSum

#check accepted_primes_eq_corrected_LSeries
#print axioms PrimeLocal.summable_prime_powers
#print axioms PrimeLocal.hasSum_prime_powers
#print axioms PrimeLocal.summable_acceptedLocalTerm
#print axioms PrimeLocal.summable_norm_accepted_primes
#print axioms PrimeLocal.accepted_primes_eq_corrected_LSeries
#print axioms PrimeLocal.hasSum_accepted_primes
#check PrimeLocal.prime_local_expansion
#check PrimeLocal.hasSum_prime_powers
#check PrimeLocal.summable_norm_accepted_primes
#check PrimeLocal.hasSum_accepted_primes
#check coprime30_LSeries_eq_accepted_primes
#print axioms PrimeLocal.prime_local_expansion
#print axioms PrimeLocal.coprime30_LSeries_eq_accepted_primes

end PrimeLocal

/-!
# The accepted-prime Lambert series to corrected D40

Both ingredients are proved in this package, for `1 < s.re`.
This is an exact generating-function identity, not a zero-free statement or an
argument principle.  No conjecture about RH or GRH is asserted.
-/

namespace PrimeEndingD40

/-- The actual accepted primes generate the corrected zeta logarithmic
derivative with all three local corrections, in their convergence half-plane. -/
theorem accepted_primes_D40 {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) =
      -deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1)) := by
  exact (PrimeLocal.accepted_primes_eq_corrected_LSeries hs).trans
    (CorrectedD40.D40 hs)

/-- Convergence is explicitly witnessed by `HasSum`; this is not merely a
value assigned by `tsum` or a partial-sum heuristic. -/
theorem hasSum_accepted_primes_D40 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0)
      (-deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1))) := by
  rw [← CorrectedD40.D40 hs]
  exact PrimeLocal.hasSum_accepted_primes hs

#print axioms PrimeEndingD40.accepted_primes_D40
#print axioms PrimeEndingD40.hasSum_accepted_primes_D40

end PrimeEndingD40

/-!
# Prime-power support of the von Mangoldt function

This file is independent of the prime-ending development. It turns the
`IsPrimePow` formulation in Mathlib into the explicit positive-exponent
representation used by prime-generating-function arguments. It also records
the exact coprime-to-30 support statement: only prime powers whose prime base
is greater than five survive.
-/

open scoped ArithmeticFunction
open ArithmeticFunction

namespace PrimeEndingD40

/-- Nonvanishing of `Λ` has an explicit prime-power representation with a
strictly positive exponent. -/
theorem vonMangoldt_ne_zero_iff_exists_prime_pow {n : ℕ} :
    Λ n ≠ 0 ↔ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p ^ k = n := by
  rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff]

/-- Vanishing of `Λ` says exactly that no positive power of a prime represents
the argument. -/
theorem vonMangoldt_eq_zero_iff_forall_prime_pow {n : ℕ} :
    Λ n = 0 ↔ ∀ p k : ℕ, p.Prime → 0 < k → p ^ k ≠ n := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  constructor
  · intro hn p k hp hk hpk
    exact hn ((isPrimePow_nat_iff n).2 ⟨p, k, hp, hk, hpk⟩)
  · intro h hn
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).1 hn
    exact h p k hp hk hpk

/-- Evaluation on any explicit prime-power representation. -/
theorem vonMangoldt_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Λ (p ^ k) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- The value of `Λ n` is determined by any prime-power representation of `n`. -/
theorem vonMangoldt_eq_log_of_eq_prime_pow {n p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hpk : p ^ k = n) :
    Λ n = Real.log p := by
  subst n
  exact vonMangoldt_prime_pow hp hk

/-- Two positive-exponent representations of the same prime power have the
same prime base and the same exponent. -/
theorem prime_power_representation_unique {p q k l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hk : 0 < k) (hl : 0 < l)
    (h : p ^ k = q ^ l) : p = q ∧ k = l :=
  hp.pow_inj' hq hk.ne' hl.ne' h

/-- For a prime, coprimality to 30 is equivalent to being greater than five. -/
theorem prime_coprime_30_iff {p : ℕ} (hp : p.Prime) :
    p.Coprime 30 ↔ 5 < p := by
  constructor
  · intro hcop
    by_contra h
    have hp_le : p ≤ 5 := Nat.le_of_not_gt h
    have hp_ge : 2 ≤ p := hp.two_le
    interval_cases p <;> norm_num [Nat.Coprime] at hcop
  · intro h5
    have h2 : ¬p ∣ 2 := by
      intro hd
      have := Nat.prime_two.eq_one_or_self_of_dvd p hd
      omega
    have h3 : ¬p ∣ 3 := by
      intro hd
      have := Nat.prime_three.eq_one_or_self_of_dvd p hd
      omega
    have h5' : ¬p ∣ 5 := by
      intro hd
      have := (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p hd
      omega
    have hc2 : p.Coprime 2 := (hp.coprime_iff_not_dvd).2 h2
    have hc3 : p.Coprime 3 := (hp.coprime_iff_not_dvd).2 h3
    have hc5 : p.Coprime 5 := (hp.coprime_iff_not_dvd).2 h5'
    have hc6 : p.Coprime (2 * 3) := (Nat.coprime_mul_iff_right).2 ⟨hc2, hc3⟩
    have hc30 : p.Coprime ((2 * 3) * 5) := (Nat.coprime_mul_iff_right).2 ⟨hc6, hc5⟩
    norm_num at hc30 ⊢
    exact hc30

/-- The coprime-to-30 support of `Λ` consists precisely of positive powers of
primes greater than five. -/
theorem coprime_vonMangoldt_ne_zero_iff {n : ℕ} :
    n.Coprime 30 ∧ Λ n ≠ 0 ↔
      ∃ p k : ℕ, p.Prime ∧ 5 < p ∧ 0 < k ∧ p ^ k = n := by
  constructor
  · rintro ⟨hcop, hn⟩
    obtain ⟨p, k, hp, hk, hpk⟩ := vonMangoldt_ne_zero_iff_exists_prime_pow.1 hn
    refine ⟨p, k, hp, ?_, hk, hpk⟩
    rw [← prime_coprime_30_iff hp]
    rw [← Nat.coprime_pow_left_iff hk p 30, hpk]
    exact hcop
  · rintro ⟨p, k, hp, h5, hk, rfl⟩
    have hpc : p.Coprime 30 := (prime_coprime_30_iff hp).2 h5
    exact ⟨(Nat.coprime_pow_left_iff hk p 30).2 hpc,
      vonMangoldt_ne_zero_iff_exists_prime_pow.2 ⟨p, k, hp, hk, rfl⟩⟩

/-- On the coprime-to-30 support, the coefficient attached to a prime power is
exactly the real logarithm of its (unique) prime base. -/
theorem coprime_vonMangoldt_eq_log_of_eq_prime_pow {n p k : ℕ}
    (hp : p.Prime) (h5 : 5 < p) (hk : 0 < k) (hpk : p ^ k = n) :
    n.Coprime 30 ∧ Λ n = Real.log p := by
  subst n
  exact ⟨(Nat.coprime_pow_left_iff hk p 30).2 ((prime_coprime_30_iff hp).2 h5),
    vonMangoldt_prime_pow hp hk⟩

end PrimeEndingD40

#print axioms PrimeEndingD40.vonMangoldt_ne_zero_iff_exists_prime_pow
#print axioms PrimeEndingD40.vonMangoldt_eq_zero_iff_forall_prime_pow
#print axioms PrimeEndingD40.vonMangoldt_prime_pow
#print axioms PrimeEndingD40.vonMangoldt_eq_log_of_eq_prime_pow
#print axioms PrimeEndingD40.prime_power_representation_unique
#print axioms PrimeEndingD40.prime_coprime_30_iff
#print axioms PrimeEndingD40.coprime_vonMangoldt_ne_zero_iff
#print axioms PrimeEndingD40.coprime_vonMangoldt_eq_log_of_eq_prime_pow

open scoped BigOperators

namespace PrimeEnding.FourChannel

noncomputable section

private lemma totient_ten : Nat.totient 10 = 4 := by decide

/-- Orthogonality of a multiplicative character summed over the four units modulo 10. -/
lemma unit_character_sum (ψ : DirichletCharacter ℂ 10) :
    (∑ u : (ZMod 10)ˣ, ψ u) = if ψ = 1 then (4 : ℂ) else 0 := by
  classical
  by_cases hψ : ψ = 1
  · subst ψ
    simp only [MulChar.one_apply_coe, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [ZMod.card_units_eq_totient, totient_ten]
    norm_num
  · rw [if_neg hψ]
    rcases MulChar.ne_one_iff.mp hψ with ⟨b, hb⟩
    refine eq_zero_of_mul_eq_self_left hb ?_
    simpa only [Finset.mul_sum, ← map_mul, Equiv.coe_mulLeft, Units.val_mul] using
      Equiv.sum_comp (Equiv.mulLeft b) (fun a : (ZMod 10)ˣ => ψ a)

/-- Inverse-character evaluation on a unit, written with inversion in `ZMod 10`. -/
lemma character_inv_unit (χ : DirichletCharacter ℂ 10) (u : (ZMod 10)ˣ) :
    χ⁻¹ u = χ (u : ZMod 10)⁻¹ := by
  rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

/-- The four power-residue channels attached to arbitrary character coefficients.
The argument is the prime-power residue itself, not the residue of a prime base. -/
def channelResidual (v : DirichletCharacter ℂ 10 → ℂ) (u : (ZMod 10)ˣ) : ℂ :=
  -(1 / 4) * ∑ χ, χ (u : ZMod 10)⁻¹ * v χ

/-- Inversion of all four modulo-10 character channels jointly. -/
theorem sum_channelResidual (v : DirichletCharacter ℂ 10 → ℂ)
    (κ : DirichletCharacter ℂ 10) :
    (∑ u : (ZMod 10)ˣ, κ u * channelResidual v u) = -v κ := by
  classical
  have horth (χ : DirichletCharacter ℂ 10) :
      (∑ u : (ZMod 10)ˣ, (κ * χ⁻¹) u) = if χ = κ then (4 : ℂ) else 0 := by
    rw [unit_character_sum]
    simp only [mul_inv_eq_one, eq_comm]
  calc
    (∑ u : (ZMod 10)ˣ, κ u * channelResidual v u) =
        ∑ χ, ∑ u : (ZMod 10)ˣ, -(1 / 4) * ((κ * χ⁻¹) u * v χ) := by
      simp only [channelResidual, Finset.mul_sum, MulChar.mul_apply, ← character_inv_unit]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = -(1 / 4) * ∑ χ, (∑ u : (ZMod 10)ˣ, (κ * χ⁻¹) u) * v χ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.sum_mul, Finset.mul_sum]
    _ = -(1 / 4) * ∑ χ, (if χ = κ then (4 : ℂ) else 0) * v χ := by
      simp only [horth]
    _ = -v κ := by simp

/-- Recover character coefficients from four arbitrary power-residue channels. -/
def recoveredCoefficients (r : (ZMod 10)ˣ → ℂ) (κ : DirichletCharacter ℂ 10) : ℂ :=
  -(∑ u : (ZMod 10)ˣ, κ u * r u)

@[simp] theorem recoveredCoefficients_channelResidual
    (v : DirichletCharacter ℂ 10 → ℂ) :
    recoveredCoefficients (channelResidual v) = v := by
  funext κ
  rw [recoveredCoefficients, sum_channelResidual, neg_neg]

@[simp] theorem channelResidual_recoveredCoefficients
    (r : (ZMod 10)ˣ → ℂ) :
    channelResidual (recoveredCoefficients r) = r := by
  classical
  funext a
  have horth (u : (ZMod 10)ˣ) :
      (∑ χ : DirichletCharacter ℂ 10, χ (a : ZMod 10)⁻¹ * χ u) =
        if u = a then (4 : ℂ) else 0 := by
    simpa [totient_ten, Units.ext_iff, eq_comm] using
      (DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (u : ZMod 10))
  calc
    channelResidual (recoveredCoefficients r) a =
        ∑ u : (ZMod 10)ˣ, ∑ χ : DirichletCharacter ℂ 10,
          (1 / 4) * (χ (a : ZMod 10)⁻¹ * χ u * r u) := by
      simp only [channelResidual, recoveredCoefficients, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = (1 / 4) * ∑ u : (ZMod 10)ˣ,
        (∑ χ : DirichletCharacter ℂ 10, χ (a : ZMod 10)⁻¹ * χ u) * r u := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul, Finset.mul_sum]
    _ = (1 / 4) * ∑ u : (ZMod 10)ˣ, (if u = a then (4 : ℂ) else 0) * r u := by
      simp only [horth]
    _ = r a := by simp

/-- Canonical invertible transform between character coefficients and four residue channels. -/
def channelEquiv : (DirichletCharacter ℂ 10 → ℂ) ≃ ((ZMod 10)ˣ → ℂ) where
  toFun := channelResidual
  invFun := recoveredCoefficients
  left_inv := recoveredCoefficients_channelResidual
  right_inv := channelResidual_recoveredCoefficients

/-- Vanishing of all four power-residue channels recovers vanishing of every
character coefficient.  No one-channel cancellation assertion is made. -/
theorem coefficients_eq_zero_of_channels_eq_zero
    (v : DirichletCharacter ℂ 10 → ℂ)
    (h : ∀ u, channelResidual v u = 0) (κ : DirichletCharacter ℂ 10) : v κ = 0 := by
  have hk : -v κ = 0 := by
    rw [← sum_channelResidual v κ]
    simp [h]
  exact neg_eq_zero.mp hk

/-- The four allowed last-digit residues, as units modulo 10. -/
def endingOne : (ZMod 10)ˣ := ZMod.unitOfCoprime 1 (by norm_num)
def endingThree : (ZMod 10)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
def endingSeven : (ZMod 10)ˣ := ZMod.unitOfCoprime 7 (by norm_num)
def endingNine : (ZMod 10)ˣ := ZMod.unitOfCoprime 9 (by norm_num)

@[simp] lemma endingOne_coe : (endingOne : ZMod 10) = 1 := by
  exact ZMod.coe_unitOfCoprime 1 _
@[simp] lemma endingThree_coe : (endingThree : ZMod 10) = 3 := by
  exact ZMod.coe_unitOfCoprime 3 _
@[simp] lemma endingSeven_coe : (endingSeven : ZMod 10) = 7 := by
  exact ZMod.coe_unitOfCoprime 7 _
@[simp] lemma endingNine_coe : (endingNine : ZMod 10) = 9 := by
  exact ZMod.coe_unitOfCoprime 9 _

/-- There are no residue indices beyond the four displayed channels. -/
lemma unit_eq_one_or_three_or_seven_or_nine (u : (ZMod 10)ˣ) :
    u = endingOne ∨ u = endingThree ∨ u = endingSeven ∨ u = endingNine := by
  have h : ∀ u : (ZMod 10)ˣ,
      u = endingOne ∨ u = endingThree ∨ u = endingSeven ∨ u = endingNine := by
    decide
  exact h u

/-- Every unit-indexed sum is exactly the sum over endings 1, 3, 7 and 9. -/
lemma sum_units_eq_four_endings (f : (ZMod 10)ˣ → ℂ) :
    (∑ u : (ZMod 10)ˣ, f u) =
      f endingOne + f endingThree + f endingSeven + f endingNine := by
  have huniv : (Finset.univ : Finset (ZMod 10)ˣ) =
      {endingOne, endingThree, endingSeven, endingNine} := by decide
  have h13 : endingOne ≠ endingThree := by decide
  have h17 : endingOne ≠ endingSeven := by decide
  have h19 : endingOne ≠ endingNine := by decide
  have h37 : endingThree ≠ endingSeven := by decide
  have h39 : endingThree ≠ endingNine := by decide
  have h79 : endingSeven ≠ endingNine := by decide
  rw [huniv]
  simp [Finset.sum_insert, h13, h17, h19, h37, h39, h79]
  ring

/-- Explicit four-channel inversion, with no auxiliary unit indices. -/
theorem four_ending_inversion (v : DirichletCharacter ℂ 10 → ℂ)
    (κ : DirichletCharacter ℂ 10) :
    κ endingOne * channelResidual v endingOne +
      κ endingThree * channelResidual v endingThree +
      κ endingSeven * channelResidual v endingSeven +
      κ endingNine * channelResidual v endingNine = -v κ := by
  rw [← sum_channelResidual, sum_units_eq_four_endings]

/-- Joint vanishing on precisely the four standard power-residue channels. -/
theorem coefficients_eq_zero_of_four_endings_eq_zero
    (v : DirichletCharacter ℂ 10 → ℂ)
    (h1 : channelResidual v endingOne = 0)
    (h3 : channelResidual v endingThree = 0)
    (h7 : channelResidual v endingSeven = 0)
    (h9 : channelResidual v endingNine = 0) (κ : DirichletCharacter ℂ 10) : v κ = 0 := by
  apply coefficients_eq_zero_of_channels_eq_zero v _ κ
  intro u
  rcases unit_eq_one_or_three_or_seven_or_nine u with rfl | rfl | rfl | rfl
  · exact h1
  · exact h3
  · exact h7
  · exact h9

/-- Residue selection is by the prime power `n`, never by a separate prime base. -/
def powerResidueIndicator (u n : ℕ) : ℂ := if n % 10 = u then 1 else 0

/-- `169 = 13²` selects power-residue channel 9, although its base ends in 3. -/
theorem power_not_base_169 :
    13 ^ 2 = 169 ∧ 13 % 10 = 3 ∧
      powerResidueIndicator 9 (13 ^ 2) = 1 ∧ powerResidueIndicator 3 (13 ^ 2) = 0 := by
  norm_num [powerResidueIndicator]

/-- `343 = 7³` selects power-residue channel 3, although its base ends in 7. -/
theorem power_not_base_343 :
    7 ^ 3 = 343 ∧ 7 % 10 = 7 ∧
      powerResidueIndicator 3 (7 ^ 3) = 1 ∧ powerResidueIndicator 7 (7 ^ 3) = 0 := by
  norm_num [powerResidueIndicator]

end

end PrimeEnding.FourChannel

/-!
# Finite meromorphic input for a rectangle argument principle

This file contains two ingredients for a genuine contour count.  First, the
logarithmic derivative of a meromorphic function is decomposed into its finite
divisor sum and the logarithmic derivative of a nonvanishing analytic factor.
Second, the rectangle integral of that analytic factor vanishes.  No statement
about the number of zeros of zeta or of an L-function is made here.
-/

namespace RectangleArgument

open Filter Function Metric Set Topology
open scoped Interval

noncomputable section


/-- The logarithmic derivative of an analytic nonvanishing function is again
analytic on neighborhoods of the same set. -/
theorem analyticOnNhd_logDeriv {g : ℂ → ℂ} {U : Set ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hne : ∀ z ∈ U, g z ≠ 0) :
    AnalyticOnNhd ℂ (logDeriv g) U := by
  exact hg.deriv.div hg hne

/-- Cauchy--Goursat for the logarithmic derivative of a nonvanishing analytic
factor.  Analyticity is required only on neighborhoods of the closed rectangle;
no globally smooth extension is postulated. -/
theorem boundaryIntegral_logDeriv_eq_zero {g : ℂ → ℂ} {z w : ℂ}
    {R : Set ℂ} (hR : R = [[z.re, w.re]] ×ℂ [[z.im, w.im]])
    (hg : AnalyticOnNhd ℂ g R) (hne : ∀ x ∈ R, g x ≠ 0) :
    boundaryIntegral (logDeriv g) z w = 0 := by
  subst R
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (logDeriv g) z w (analyticOnNhd_logDeriv hg hne).differentiableOn


/-- The logarithmic derivative of a finite-support factorized rational function
is the weighted sum of its simple-pole terms, away from a codiscrete set. -/
theorem logDeriv_factorizedRational_eventuallyEq {D : ℂ → ℤ} {U : Set ℂ}
    (hD : D.support.Finite) :
    logDeriv (∏ᶠ u, (· - u) ^ D u) =ᶠ[codiscreteWithin U]
      (fun z ↦ ∑ᶠ u, (D u : ℂ) / (z - u)) := by
  have hmero : ∀ u : ℂ, MeromorphicOn (fun z : ℂ ↦ z - u) U := by
    intro u
    exact MeromorphicOn.id.fun_sub (MeromorphicOn.const u)
  have horder : ∀ (u x : ℂ), x ∈ U →
      meromorphicOrderAt (fun z : ℂ ↦ z - u) x ≠ ⊤ := by
    intro u x hx
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (by fun_prop)).2
    by_cases hxu : x = u
    · subst x
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [mem_compl_iff, mem_singleton_iff, ne_eq, sub_eq_zero] using hz
    · filter_upwards [((by fun_prop : ContinuousAt (fun z : ℂ ↦ z - u) x).eventually_ne
        (sub_ne_zero.mpr hxu)).filter_mono nhdsWithin_le_nhds] with z hz
      exact hz
  filter_upwards [MeromorphicOn.logDeriv_finprod_zpow_eventuallyEq
    (U := U) (F := fun u z ↦ z - u) hD hmero horder] with z hz
  rw [hz]
  apply finsum_congr
  intro u
  simp [logDeriv_apply, zsmul_eq_mul, div_eq_mul_inv, mul_comm]


/-- A general meromorphic function with finite divisor support has the exact
 logarithmic-derivative decomposition expected by the argument principle.  The
identity is on a codiscrete subset of the open domain, so it does not assign a
value to a pole or totalize away any singularity. -/
theorem exists_logDeriv_divisor_decomposition {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : MeromorphicOn f U)
    (horder : ∀ u : U, meromorphicOrderAt f u ≠ ⊤)
    (hfinite : (MeromorphicOn.divisor f U).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ u : U, g u ≠ 0) ∧
      logDeriv f =ᶠ[codiscreteWithin U]
        (fun z ↦ (∑ᶠ u, (MeromorphicOn.divisor f U u : ℂ) / (z - u)) + logDeriv g z) := by
  obtain ⟨g, hg, hgne, hfac⟩ := hf.extract_zeros_poles horder hfinite
  let φ : ℂ → ℂ := ∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f U u
  have hφ : MeromorphicOn φ U :=
    (Function.FactorizedRational.meromorphicNFOn
      (fun u ↦ MeromorphicOn.divisor f U u) U).meromorphicOn
  have hφorder : ∀ x ∈ U, meromorphicOrderAt φ x ≠ ⊤ := by
    intro x hx
    exact Function.FactorizedRational.meromorphicOrderAt_ne_top
      (fun u ↦ MeromorphicOn.divisor f U u)
  have hgorder : ∀ x ∈ U, meromorphicOrderAt g x ≠ ⊤ := by
    intro x hx
    rw [(hg x hx).meromorphicOrderAt_eq,
      (hg x hx).analyticOrderAt_eq_zero.2 (hgne ⟨x, hx⟩)]
    simp
  have hfac' : f =ᶠ[codiscreteWithin U] φ * g := by
    simpa only [φ, Pi.smul_def, smul_eq_mul] using hfac
  have hleft : logDeriv f =ᶠ[codiscreteWithin U] logDeriv (φ * g) :=
    logDeriv_congr_codiscreteWithin hU hfac'
  have hmul : logDeriv (φ * g) =ᶠ[codiscreteWithin U] logDeriv φ + logDeriv g :=
    hφ.logDeriv_mul_eventuallyEq hg.meromorphicOn hφorder hgorder
  have hphi : logDeriv φ =ᶠ[codiscreteWithin U]
      (fun z ↦ ∑ᶠ u, (MeromorphicOn.divisor f U u : ℂ) / (z - u)) :=
    logDeriv_factorizedRational_eventuallyEq hfinite
  refine ⟨g, hg, hgne, hleft.trans (hmul.trans ?_)⟩
  exact hphi.fun_add (Filter.EventuallyEq.rfl)


/-- Compact-domain packaging of the two argument-principle ingredients.  If the
closed rectangle lies in the interior of a compact meromorphicity domain, then
there is a nonvanishing analytic background whose rectangle integral is zero,
and the logarithmic derivative of the original function is its finite divisor
sum plus that background, codiscretely on the interior. -/
theorem exists_logDeriv_divisor_decomposition_and_boundaryIntegral_eq_zero
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : MeromorphicOn f K) (horder : ∀ u : K, meromorphicOrderAt f u ≠ ⊤)
    {z w : ℂ} (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ interior K) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (interior K) ∧
      (∀ u : interior K, g u ≠ 0) ∧
      logDeriv f =ᶠ[codiscreteWithin (interior K)]
        (fun x ↦ (∑ᶠ u, (MeromorphicOn.divisor f (interior K) u : ℂ) / (x - u)) +
          logDeriv g x) ∧
      boundaryIntegral (logDeriv g) z w = 0 := by
  have hsub : MeromorphicOn f (interior K) := hf.mono_set interior_subset
  have hord : ∀ u : interior K, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    exact horder ⟨u, interior_subset u.property⟩
  have hfinite : (MeromorphicOn.divisor f (interior K)).support.Finite :=
    hf.divisor_support_finite_of_subset hK interior_subset
  obtain ⟨g, hg, hgne, hdecomp⟩ :=
    exists_logDeriv_divisor_decomposition isOpen_interior hsub hord hfinite
  refine ⟨g, hg, hgne, hdecomp, ?_⟩
  exact boundaryIntegral_logDeriv_eq_zero rfl (hg.mono hrect)
    (fun x hx ↦ hgne ⟨x, hrect hx⟩)

end

end RectangleArgument

#print axioms RectangleArgument.analyticOnNhd_logDeriv
#print axioms RectangleArgument.boundaryIntegral_logDeriv_eq_zero
#print axioms RectangleArgument.logDeriv_factorizedRational_eventuallyEq
#print axioms RectangleArgument.exists_logDeriv_divisor_decomposition
#print axioms RectangleArgument.exists_logDeriv_divisor_decomposition_and_boundaryIntegral_eq_zero

open RectangleArgument Filter Function Metric Set Topology in
open scoped Interval in
theorem solution
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : MeromorphicOn f K) (horder : ∀ u : K, meromorphicOrderAt f u ≠ ⊤)
    {z w : ℂ} (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ interior K) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (interior K) ∧
      (∀ u : interior K, g u ≠ 0) ∧
      logDeriv f =ᶠ[codiscreteWithin (interior K)]
        (fun x ↦ (∑ᶠ u, (MeromorphicOn.divisor f (interior K) u : ℂ) / (x - u)) +
          logDeriv g x) ∧
      boundaryIntegral (logDeriv g) z w = 0 := by
  exact RectangleArgument.exists_logDeriv_divisor_decomposition_and_boundaryIntegral_eq_zero hK hf horder hrect
