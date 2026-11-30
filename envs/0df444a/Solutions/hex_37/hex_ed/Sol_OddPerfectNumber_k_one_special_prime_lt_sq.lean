-- Prove2me | solution 1 for OddPerfectNumber.k_one_special_prime_lt_sq
-- status  : ACCEPTED   (prove)
-- author  : @Gabewhigham
-- created : 2026-09-11T13:09:50.627238+00:00
-- url     : https://prove2.me/submissions/0eaa122b-5520-4093-b746-a534e63ce0d1

import Theorems.hex_6b.hex_95.Thm_OddPerfectNumber_sylvester_five_distinct_prime_factors

open Finset

namespace DHP

lemma sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ k).divisors, d = ∑ i ∈ range (k + 1), p ^ i := by
  rw [Nat.sum_divisors_prime_pow hp]

lemma geom_succ (q n : ℕ) : ∑ i ∈ range (n + 1), q ^ i = q * (∑ i ∈ range n, q ^ i) + 1 := by
  rw [Finset.sum_range_succ']
  simp [Finset.mul_sum, pow_succ, mul_comm]

lemma geom_mod (p n r : ℕ) (h : p % r = 1 % r) :
    (∑ i ∈ range n, p ^ i) % r = n % r := by
  rw [Finset.sum_nat_mod]
  have hstep : ∀ i ∈ range n, p ^ i % r = 1 % r := by
    intro i _
    rw [Nat.pow_mod, h, ← Nat.pow_mod, one_pow]
  rw [Finset.sum_congr rfl hstep]
  simp [Finset.sum_const]

end DHP


namespace DrisSupport

/-- `Ω` is monotone under divisibility. -/
lemma bigOmega_mono {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    a.primeFactorsList.length ≤ b.primeFactorsList.length := by
  obtain ⟨c, rfl⟩ := h
  have ha : a ≠ 0 := by rintro rfl; simp at hb
  have hc : c ≠ 0 := by rintro rfl; simp at hb
  have := ArithmeticFunction.cardFactors_mul (m := a) (n := c) ha hc
  simp only [ArithmeticFunction.cardFactors_apply] at this
  omega

/-- A product of `E.card` factors each exceeding `1` has at least `E.card` prime factors,
counted with multiplicity. -/
lemma card_le_bigOmega_prod (f : ℕ → ℕ) :
    ∀ (E : Finset ℕ), (∀ q ∈ E, 1 < f q) →
      E.card ≤ (∏ q ∈ E, f q).primeFactorsList.length := by
  intro E
  induction E using Finset.induction_on with
  | empty => intro _; simp
  | insert a E ha ih =>
      intro hf
      have hfa : 1 < f a := hf a (Finset.mem_insert_self _ _)
      have hrest : ∀ q ∈ E, 1 < f q := fun q hq => hf q (Finset.mem_insert_of_mem hq)
      have hprod0 : (∏ q ∈ E, f q) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr ?_
        intro q hq
        have := hrest q hq
        omega
      have hfa0 : f a ≠ 0 := by omega
      have hlen := ArithmeticFunction.cardFactors_mul (m := f a) (n := ∏ q ∈ E, f q) hfa0 hprod0
      simp only [ArithmeticFunction.cardFactors_apply] at hlen
      have hfa1 : 1 ≤ (f a).primeFactorsList.length := by
        have hpos : 0 < ArithmeticFunction.cardFactors (f a) :=
          ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hfa
        rw [ArithmeticFunction.cardFactors_apply] at hpos
        omega
      have := ih hrest
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hlen]
      omega

/-- The divisor sum of a square, factored into its local divisor sums. -/
lemma sigma_sq_local_prod {m : ℕ} (hm : m ≠ 0) :
    (∑ x ∈ (m ^ 2).divisors, x) =
      ∏ q ∈ (m ^ 2).primeFactors, ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i := by
  have hm2 : (m ^ 2) ≠ 0 := pow_ne_zero _ hm
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).multiplicative_factorization
    (ArithmeticFunction.sigma 1) hm2
  rw [ArithmeticFunction.sigma_one_apply] at h
  rw [h, Finsupp.prod]
  rw [Nat.support_factorization]
  refine Finset.prod_congr rfl ?_
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rw [ArithmeticFunction.sigma_one_apply, DHP.sigma_prime_pow q _ hqp]

/-- Each local divisor sum of `m²` exceeds `1`. -/
lemma one_lt_local {m q : ℕ} (hm : m ≠ 0) (hq : q ∈ (m ^ 2).primeFactors) :
    1 < ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq2 := hqp.two_le
  have hpos : (m ^ 2).factorization q ≠ 0 := by
    have := Nat.Prime.factorization_pos_of_dvd hqp (pow_ne_zero _ hm)
      (Nat.dvd_of_mem_primeFactors hq)
    omega
  have hmem : 1 ∈ range ((m ^ 2).factorization q + 1) := Finset.mem_range.mpr (by omega)
  have := Finset.single_le_sum (f := fun i => q ^ i) (fun i _ => Nat.zero_le _) hmem
  simp only [pow_one] at this
  omega

/-- A prime factor of `m²` is odd when `m` is odd. -/
lemma prime_factor_odd {m q : ℕ} (hm : Odd m) (hq : q ∈ (m ^ 2).primeFactors) : q % 2 = 1 := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqm : q ∣ m ^ 2 := Nat.dvd_of_mem_primeFactors hq
  rcases hqp.eq_two_or_odd with h | h
  · subst h
    have : (2 : ℕ) ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hqm
    rw [Nat.odd_iff] at hm
    omega
  · exact h

/-- Each local divisor sum of `m²` is odd, when `m` is odd. -/
lemma local_odd {m q : ℕ} (hm : Odd m) (hq : q ∈ (m ^ 2).primeFactors) :
    (∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i) % 2 = 1 := by
  have hqodd : q % 2 = 1 := prime_factor_odd hm hq
  have hE : (m ^ 2).factorization q = 2 * m.factorization q := by
    rw [Nat.factorization_pow]
    simp
  rw [DHP.geom_mod q ((m ^ 2).factorization q + 1) 2 (by omega), hE]
  omega

/-- The divisor sum of an odd square is odd. -/
lemma sigma_sq_odd {m : ℕ} (hm : Odd m) (hm0 : m ≠ 0) :
    (∑ x ∈ (m ^ 2).divisors, x) % 2 = 1 := by
  rw [sigma_sq_local_prod hm0, Finset.prod_nat_mod]
  rw [Finset.prod_congr rfl (fun q hq => local_odd hm hq)]
  simp

/-- **Structural core.**  In a Dris configuration there is a set `E` of primes dividing `m`,
containing all but at most `k` of them, whose local divisor sums multiply to a divisor of the
index `s`. -/
theorem exists_nonsource_subset {p k m s : ℕ} (hp : p.Prime) (hm : Odd m)
    (hpm : ¬ p ∣ m)
    (h1 : 2 * m ^ 2 = (∑ d ∈ (p ^ k).divisors, d) * s)
    (h2 : (∑ x ∈ (m ^ 2).divisors, x) = p ^ k * s) :
    ∃ E : Finset ℕ, E ⊆ m.primeFactors ∧ m.primeFactors.card ≤ k + E.card ∧
      (∏ q ∈ E, ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i) ∣ s := by
  have hp2 := hp.two_le
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hm20 : m ^ 2 ≠ 0 := pow_ne_zero _ hm0
  -- the index is odd, hence divides `m²`, hence is prime to `p`
  have hsodd : s % 2 = 1 := by
    have hsdvd : s ∣ (∑ x ∈ (m ^ 2).divisors, x) := ⟨p ^ k, by rw [h2]; ring⟩
    have hodd := sigma_sq_odd hm hm0
    have h2s : ¬ (2 ∣ s) := by
      intro hd
      have := hd.trans hsdvd
      omega
    omega
  have hs0 : s ≠ 0 := by omega
  have hsm : s ∣ m ^ 2 := by
    have hd : s ∣ 2 * m ^ 2 := ⟨_, by rw [h1]; ring⟩
    have hcop : Nat.Coprime s 2 :=
      (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm)
    exact hcop.dvd_of_dvd_mul_left hd
  have hps : ¬ p ∣ s := by
    intro hdvd
    exact hpm (hp.dvd_of_dvd_pow (dvd_trans hdvd hsm))
  -- the local decomposition of `σ(m²)`
  set F : ℕ → ℕ := fun q => ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i with hF
  have hprod : ∏ q ∈ (m ^ 2).primeFactors, F q = p ^ k * s := by
    rw [hF, ← sigma_sq_local_prod hm0, h2]
  have hF1 : ∀ q ∈ (m ^ 2).primeFactors, 1 < F q := fun q hq => one_lt_local hm0 hq
  classical
  set S : Finset ℕ := (m ^ 2).primeFactors.filter (fun q => p ∣ F q) with hS
  set E : Finset ℕ := (m ^ 2).primeFactors.filter (fun q => ¬ p ∣ F q) with hE
  have hcards : S.card + E.card = (m ^ 2).primeFactors.card := by
    rw [hS, hE]
    exact Finset.card_filter_add_card_filter_not _
  -- the `p`-sources: at most `k` of them
  have hSk : S.card ≤ k := by
    have hdvd : p ^ S.card ∣ ∏ q ∈ S, F q := by
      calc p ^ S.card = ∏ _q ∈ S, p := by rw [Finset.prod_const]
        _ ∣ ∏ q ∈ S, F q := by
            refine Finset.prod_dvd_prod_of_dvd _ _ ?_
            intro q hq
            exact (Finset.mem_filter.mp hq).2
    have hsub : S ⊆ (m ^ 2).primeFactors := Finset.filter_subset _ _
    have hdvd2 : p ^ S.card ∣ p ^ k * s :=
      hdvd.trans (hprod ▸ Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have hcop : Nat.Coprime (p ^ S.card) s :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hps)
    have hpk : p ^ S.card ∣ p ^ k := hcop.dvd_of_dvd_mul_right hdvd2
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpk
  -- the remaining primes: their local divisor sums multiply to a divisor of `s`
  have hsub : E ⊆ (m ^ 2).primeFactors := Finset.filter_subset _ _
  have hdvd : (∏ q ∈ E, F q) ∣ p ^ k * s :=
    hprod ▸ Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hnp : ¬ p ∣ ∏ q ∈ E, F q := by
    intro hdvd'
    obtain ⟨q, hq, hq'⟩ := (Prime.dvd_finset_prod_iff hp.prime F).mp hdvd'
    exact (Finset.mem_filter.mp hq).2 hq'
  have hcop : Nat.Coprime (∏ q ∈ E, F q) (p ^ k) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnp).symm
  have hdvds : (∏ q ∈ E, F q) ∣ s := hcop.dvd_of_dvd_mul_left hdvd
  have hpf : (m ^ 2).primeFactors = m.primeFactors := Nat.primeFactors_pow m (by norm_num)
  refine ⟨E, ?_, ?_, hdvds⟩
  · exact hpf ▸ hsub
  · rw [← hpf]
    omega

/-- Every local divisor sum of `m²`, for `m` odd, is at least `13`. -/
lemma thirteen_le_local {m q : ℕ} (hm : Odd m) (hm0 : m ≠ 0) (hq : q ∈ (m ^ 2).primeFactors) :
    13 ≤ ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq3 : 3 ≤ q := by
    have h2 := hqp.two_le
    have := prime_factor_odd hm hq
    omega
  have hE : (m ^ 2).factorization q = 2 * m.factorization q := by
    rw [Nat.factorization_pow]
    simp
  have hvpos : m.factorization q ≠ 0 := by
    have hqm : q ∣ m := by
      have : q ∣ m ^ 2 := Nat.dvd_of_mem_primeFactors hq
      exact hqp.dvd_of_dvd_pow this
    have := Nat.Prime.factorization_pos_of_dvd hqp hm0 hqm
    omega
  have hsubset : ({0, 1, 2} : Finset ℕ) ⊆ range ((m ^ 2).factorization q + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    refine Finset.mem_range.mpr ?_
    omega
  have hle : ∑ i ∈ ({0, 1, 2} : Finset ℕ), q ^ i
      ≤ ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i :=
    Finset.sum_le_sum_of_subset hsubset
  have hval : ∑ i ∈ ({0, 1, 2} : Finset ℕ), q ^ i = 1 + q + q ^ 2 := by
    norm_num [Finset.sum_insert, Finset.mem_insert]
    ring
  have hq2 : 9 ≤ q ^ 2 := by nlinarith
  omega

/-- **Main counting bound.**  For a Dris configuration `2m² = σ(p^k)·s`, `σ(m²) = p^k·s`
with `p` prime, `m` odd and `p ∤ m`, the number of distinct primes dividing `m` is at most
`k + Ω(s)`. -/
theorem omega_le_exponent_add_bigOmega_index {p k m s : ℕ} (hp : p.Prime) (hm : Odd m)
    (hpm : ¬ p ∣ m)
    (h1 : 2 * m ^ 2 = (∑ d ∈ (p ^ k).divisors, d) * s)
    (h2 : (∑ x ∈ (m ^ 2).divisors, x) = p ^ k * s) :
    m.primeFactors.card ≤ k + s.primeFactorsList.length := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    have : 0 < m ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero _ hm0)
    omega
  obtain ⟨E, hEsub, hEcard, hEdvd⟩ := exists_nonsource_subset hp hm hpm h1 h2
  have hpf : (m ^ 2).primeFactors = m.primeFactors := Nat.primeFactors_pow m (by norm_num)
  have hone : ∀ q ∈ E, 1 < ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i := by
    intro q hq
    exact one_lt_local hm0 (hpf ▸ hEsub hq)
  have := (card_le_bigOmega_prod _ E hone).trans (bigOmega_mono hs0 hEdvd)
  omega

/-- **Size of the index.**  In a Dris configuration, the index `s` is at least `13` to the power
of the number of primes of `m` in excess of `k`. -/
theorem pow_thirteen_le_index {p k m s : ℕ} (hp : p.Prime) (hm : Odd m)
    (hpm : ¬ p ∣ m)
    (h1 : 2 * m ^ 2 = (∑ d ∈ (p ^ k).divisors, d) * s)
    (h2 : (∑ x ∈ (m ^ 2).divisors, x) = p ^ k * s) :
    13 ^ (m.primeFactors.card - k) ≤ s := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h1
    have : 0 < m ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero _ hm0)
    omega
  obtain ⟨E, hEsub, hEcard, hEdvd⟩ := exists_nonsource_subset hp hm hpm h1 h2
  have hpf : (m ^ 2).primeFactors = m.primeFactors := Nat.primeFactors_pow m (by norm_num)
  have hthirteen : ∀ q ∈ E, 13 ≤ ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i := by
    intro q hq
    exact thirteen_le_local hm hm0 (hpf ▸ hEsub hq)
  have hpow : 13 ^ E.card ≤ ∏ q ∈ E, ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i :=
    Finset.pow_card_le_prod E _ 13 hthirteen
  have hprodle : (∏ q ∈ E, ∑ i ∈ range ((m ^ 2).factorization q + 1), q ^ i) ≤ s :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hEdvd
  have hmono : (13 : ℕ) ^ (m.primeFactors.card - k) ≤ 13 ^ E.card :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- With Sylvester's bound `ω(N) ≥ 5` (a hypothesis here), the odd part `m` of a Dris
configuration has at least four distinct prime factors. -/
theorem four_le_omega_of_sylvester {p k m s : ℕ}
    (hsylvester : ∀ n : ℕ, Nat.Perfect n → Odd n → 5 ≤ n.primeFactors.card)
    (hp : p.Prime) (hk : k ≠ 0) (hm : Odd m) (hpm : ¬ p ∣ m)
    (h1 : 2 * m ^ 2 = (∑ d ∈ (p ^ k).divisors, d) * s)
    (h2 : (∑ x ∈ (m ^ 2).divisors, x) = p ^ k * s) :
    4 ≤ m.primeFactors.card := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hp2 := hp.two_le
  have hsodd : s % 2 = 1 := by
    have hsdvd : s ∣ (∑ x ∈ (m ^ 2).divisors, x) := ⟨p ^ k, by rw [h2]; ring⟩
    have hodd := sigma_sq_odd hm hm0
    have h2s : ¬ (2 ∣ s) := by
      intro hd
      have := hd.trans hsdvd
      omega
    omega
  -- `p` is odd: otherwise `σ(p^k)` is odd, while `2m² = σ(p^k)·s` is even with `s` odd
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · subst h
      have hgeom : (∑ d ∈ ((2 : ℕ) ^ k).divisors, d) = ∑ i ∈ range (k + 1), 2 ^ i :=
        DHP.sigma_prime_pow 2 k Nat.prime_two
      have hodd : (∑ i ∈ range (k + 1), (2 : ℕ) ^ i) % 2 = 1 := by
        rw [DHP.geom_succ]
        omega
      rw [hgeom] at h1
      have hmul : ((∑ i ∈ range (k + 1), (2 : ℕ) ^ i) * s) % 2 = 1 := by
        rw [Nat.mul_mod, hodd, hsodd]
      omega
    · exact h
  -- `N = p^k m²` is an odd perfect number
  have hcop : Nat.Coprime (p ^ k) (m ^ 2) :=
    Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  have hNpos : 0 < p ^ k * m ^ 2 := by
    have : 0 < m := Nat.pos_of_ne_zero hm0
    positivity
  have hNperfect : Nat.Perfect (p ^ k * m ^ 2) := by
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul hNpos, hcop.sum_divisors_mul, h2]
    rw [show (∑ d ∈ (p ^ k).divisors, d) * (p ^ k * s)
        = ((∑ d ∈ (p ^ k).divisors, d) * s) * p ^ k by ring, ← h1]
    ring
  have hNodd : Odd (p ^ k * m ^ 2) := ((Nat.odd_iff.mpr hpodd).pow).mul hm.pow
  have hNfac : (p ^ k * m ^ 2).primeFactors = {p} ∪ m.primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow p hk, Nat.primeFactors_pow m (by norm_num), hp.primeFactors]
  have hle : (p ^ k * m ^ 2).primeFactors.card ≤ 1 + m.primeFactors.card := by
    rw [hNfac]
    have := Finset.card_union_le ({p} : Finset ℕ) m.primeFactors
    simpa using this
  have hsyl := hsylvester _ hNperfect hNodd
  omega

/-- With Sylvester's bound `ω(N) ≥ 5` (a hypothesis here), every Dris configuration satisfies
`k + Ω(s) ≥ 4`. -/
theorem four_le_exponent_add_bigOmega_index {p k m s : ℕ}
    (hsylvester : ∀ n : ℕ, Nat.Perfect n → Odd n → 5 ≤ n.primeFactors.card)
    (hp : p.Prime) (hk : k ≠ 0) (hm : Odd m) (hpm : ¬ p ∣ m)
    (h1 : 2 * m ^ 2 = (∑ d ∈ (p ^ k).divisors, d) * s)
    (h2 : (∑ x ∈ (m ^ 2).divisors, x) = p ^ k * s) :
    4 ≤ k + s.primeFactorsList.length := by
  have h4 := four_le_omega_of_sylvester hsylvester hp hk hm hpm h1 h2
  have hcount := omega_le_exponent_add_bigOmega_index hp hm hpm h1 h2
  omega

/-- **The Dris index at the special exponent `k = 1`.**  With Sylvester's bound `ω(N) ≥ 5`
(a hypothesis here), a Dris configuration with `k = 1` has an index `s` with at least three
prime factors counted with multiplicity. -/
theorem three_le_bigOmega_index_of_k_one {p m s : ℕ}
    (hsylvester : ∀ n : ℕ, Nat.Perfect n → Odd n → 5 ≤ n.primeFactors.card)
    (hp : p.Prime) (hm : Odd m) (hpm : ¬ p ∣ m)
    (h1 : 2 * m ^ 2 = (∑ d ∈ p.divisors, d) * s)
    (h2 : (∑ x ∈ (m ^ 2).divisors, x) = p * s) :
    3 ≤ s.primeFactorsList.length := by
  have h1' : 2 * m ^ 2 = (∑ d ∈ (p ^ 1).divisors, d) * s := by rwa [pow_one]
  have h2' : (∑ x ∈ (m ^ 2).divisors, x) = p ^ 1 * s := by rwa [pow_one]
  have := four_le_exponent_add_bigOmega_index hsylvester hp (k := 1) (by norm_num) hm hpm h1' h2'
  omega

/-- **The Dris index at `k = 1` is large.**  With Sylvester's bound `ω(N) ≥ 5` (a hypothesis
here), a Dris configuration with `k = 1` has `s ≥ 13³ = 2197`. -/
theorem index_ge_of_k_one {p m s : ℕ}
    (hsylvester : ∀ n : ℕ, Nat.Perfect n → Odd n → 5 ≤ n.primeFactors.card)
    (hp : p.Prime) (hm : Odd m) (hpm : ¬ p ∣ m)
    (h1 : 2 * m ^ 2 = (∑ d ∈ p.divisors, d) * s)
    (h2 : (∑ x ∈ (m ^ 2).divisors, x) = p * s) :
    2197 ≤ s := by
  have h1' : 2 * m ^ 2 = (∑ d ∈ (p ^ 1).divisors, d) * s := by rwa [pow_one]
  have h2' : (∑ x ∈ (m ^ 2).divisors, x) = p ^ 1 * s := by rwa [pow_one]
  have hcard : 4 ≤ m.primeFactors.card :=
    four_le_omega_of_sylvester hsylvester hp (k := 1) (by norm_num) hm hpm h1' h2'
  have hpow := pow_thirteen_le_index (k := 1) hp hm hpm h1' h2'
  have hmono : (2197 : ℕ) ≤ 13 ^ (m.primeFactors.card - 1) := by
    calc (2197 : ℕ) = 13 ^ 3 := by norm_num
      _ ≤ 13 ^ (m.primeFactors.card - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **A lower bound for `m²` at the special exponent `k = 1`.**  With Sylvester's bound
`ω(N) ≥ 5` (a hypothesis here), a Dris configuration with `k = 1` satisfies `1098 p < m²`. -/
theorem special_prime_lt_sq_of_k_one {p m s : ℕ}
    (hsylvester : ∀ n : ℕ, Nat.Perfect n → Odd n → 5 ≤ n.primeFactors.card)
    (hp : p.Prime) (hm : Odd m) (hpm : ¬ p ∣ m)
    (h1 : 2 * m ^ 2 = (∑ d ∈ p.divisors, d) * s)
    (h2 : (∑ x ∈ (m ^ 2).divisors, x) = p * s) :
    1098 * p < m ^ 2 := by
  have hs := index_ge_of_k_one hsylvester hp hm hpm h1 h2
  have hsig : (∑ d ∈ p.divisors, d) = 1 + p := by
    have := DHP.sigma_prime_pow p 1 hp
    rw [pow_one] at this
    rw [this]
    simp [Finset.sum_range_succ]
  rw [hsig] at h1
  nlinarith [hp.two_le]


end DrisSupport

theorem solution (p m s : Nat) (hp : p.Prime) (hm : Odd m) (hpm : ¬ p ∣ m)
    (h1 : 2 * m ^ 2 = (∑ d ∈ p.divisors, d) * s)
    (h2 : (∑ x ∈ (m ^ 2).divisors, x) = p * s) :
    1098 * p < m ^ 2 :=
  DrisSupport.special_prime_lt_sq_of_k_one
    OddPerfectNumber.sylvester_five_distinct_prime_factors hp hm hpm h1 h2
