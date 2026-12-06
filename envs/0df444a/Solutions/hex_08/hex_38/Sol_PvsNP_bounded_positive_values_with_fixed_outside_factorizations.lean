-- Prove2me | solution 1 for PvsNP.bounded_positive_values_with_fixed_outside_factorizations
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T02:04:44.076785+00:00
-- url     : https://prove2.me/submissions/a1571678-9995-4639-af8d-e355bfe8ce9c

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.SmoothMarkerOrbit

/-- Retain exactly the prime exponents whose indices lie outside the given set. -/
def outsideFactorization (primes : Finset ℕ) (value : ℕ) : ℕ →₀ ℕ :=
  value.factorization.filter (fun p => p ∉ primes)

/-- Any exact rational update with numerator and denominator supported on
the fixed primes preserves the other prime exponents. -/
theorem outside_factorization_eq_of_mul_eq (primes : Finset ℕ) {a b m n : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (sa : a.factorization.support ⊆ primes) (sb : b.factorization.support ⊆ primes)
    (transition : a * m = b * n) :
    outsideFactorization primes m = outsideFactorization primes n := by
  ext p
  by_cases inside : p ∈ primes
  · simp [outsideFactorization, inside]
  · have az : a.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => inside (sa h))
    have bz : b.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => inside (sb h))
    have same := congrArg (fun t : ℕ => t.factorization p) transition
    rw [Nat.factorization_mul ha hm, Nat.factorization_mul hb hn,
      Finsupp.add_apply, Finsupp.add_apply, az, bz, Nat.zero_add, Nat.zero_add] at same
    simpa [outsideFactorization, Finsupp.filter_apply, inside] using same

/-- If an edge preserves the outside exponents or resets them to a listed
pattern, every reachable state stays within that same family. -/
theorem outside_factorization_mem_of_path {State : Type*} {step : State → State → Prop}
    (value : State → ℕ) (primes : Finset ℕ) (patterns : Finset (ℕ →₀ ℕ))
    {start finish : State} (initial : outsideFactorization primes (value start) ∈ patterns)
    (edge : ∀ ⦃a b⦄, step a b →
      outsideFactorization primes (value a) = outsideFactorization primes (value b) ∨
        outsideFactorization primes (value b) ∈ patterns)
    (reachable : Relation.ReflTransGen step start finish) :
    outsideFactorization primes (value finish) ∈ patterns := by
  induction reachable with
  | refl => exact initial
  | tail _ last ih =>
    rcases edge last with equal | reset
    · rwa [← equal]
    · exact reset

/-- The exponent at any prime is at most the binary logarithm of an
upper bound on the positive integer. -/
theorem factorization_le_log2_of_le {value bound p : ℕ} (positive : 0 < value)
    (upper : value ≤ bound) : value.factorization p ≤ bound.log2 := by
  by_cases hp : p.Prime
  · have dvd : p ^ value.factorization p ∣ value :=
      (hp.pow_dvd_iff_le_factorization positive.ne').mpr le_rfl
    have below := (Nat.le_of_dvd positive dvd).trans upper
    have twoBelow := (Nat.pow_le_pow_left hp.two_le _).trans below
    exact (Nat.le_log2 (Nat.ne_of_gt (positive.trans_le upper))).mpr twoBelow
  · rw [Nat.factorization_eq_zero_of_not_prime value hp]
    exact Nat.zero_le _

/-- For each possible outside factorization, at most a full vector of
bounded exponents on the chosen primes is needed to identify the value. -/
theorem card_le_outside_factorizations (primes values : Finset ℕ)
    (patterns : Finset (ℕ →₀ ℕ)) (bound : ℕ)
    (positive : ∀ value ∈ values, 0 < value)
    (upper : ∀ value ∈ values, value ≤ bound)
    (patternsCover : ∀ value ∈ values, outsideFactorization primes value ∈ patterns) :
    values.card ≤ patterns.card * (bound.log2 + 1) ^ primes.card := by
  classical
  let encode : ↥values → ↥patterns × (↥primes → Fin (bound.log2 + 1)) := fun value =>
    (⟨outsideFactorization primes value, patternsCover value value.property⟩,
      fun p => ⟨(value : ℕ).factorization p, Nat.lt_succ_of_le
        (factorization_le_log2_of_le (positive value value.property) (upper value value.property))⟩)
  have injective : Function.Injective encode := by
    intro x y same
    apply Subtype.ext
    apply Nat.factorization_inj ((positive x x.property).ne') ((positive y y.property).ne')
    ext p
    by_cases inside : p ∈ primes
    · have digit := congrArg (fun code : ↥patterns × (↥primes → Fin (bound.log2 + 1)) =>
        (code.2 ⟨p, inside⟩).val) same
      exact digit
    · have outside := congrArg (fun code : ↥patterns × (↥primes → Fin (bound.log2 + 1)) =>
        code.1.val p) same
      simpa [encode, outsideFactorization, Finsupp.filter_apply, inside] using outside
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    using Fintype.card_le_of_injective encode injective

theorem card_positive_values_with_outside_pattern (primes : Finset ℕ)
    (patterns : Finset (ℕ →₀ ℕ)) (bound : ℕ) :
    ((Finset.Icc 1 bound).filter (fun value => outsideFactorization primes value ∈ patterns)).card
      ≤ patterns.card * (bound.log2 + 1) ^ primes.card := by
  apply card_le_outside_factorizations
  · intro value belongs
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp belongs).1).1
  · intro value belongs
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp belongs).1).2
  · intro value belongs
    exact (Finset.mem_filter.mp belongs).2

end PvsNP.SmoothMarkerOrbit

theorem solution (primes : Finset ℕ) (patterns : Finset (ℕ →₀ ℕ)) (bound : ℕ) :
    ((Finset.Icc 1 bound).filter
      (fun value => value.factorization.filter (fun p => p ∉ primes) ∈ patterns)).card
      ≤ patterns.card * (bound.log2 + 1) ^ primes.card := by
  exact PvsNP.SmoothMarkerOrbit.card_positive_values_with_outside_pattern
    primes patterns bound
