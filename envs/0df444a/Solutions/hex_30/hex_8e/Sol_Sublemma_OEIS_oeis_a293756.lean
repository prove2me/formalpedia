-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a293756
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:31.794411+00:00
-- url     : https://prove2.me/submissions/a4486bf4-2218-4aaa-aa66-bd727befcb20

import Mathlib
import Definitions.hex_09.hex_de.Def_Sublemma_Rem_oeis_a293756

set_option autoImplicit false

open Problem

/-!
OEIS A293756, assuming the prime k-tuples statement as given.

`k = 1` works for `n = 0` and `k = 2` for `n = 1`. Given an even good `k₀ > 0`, apply the hypothesis
to the forms `x` and `(k₀ / d) x + d` for the divisors `d` of `k₀`. At `x = 1` their product is the
product of the primes `d + k₀ / d`, so a prime `p` not of this shape is harmless. A prime
`p = d₀ + k₀ / d₀` is odd and does not divide `k₀`; choose `x` with `k₀ x ≡ -u (mod p)` for a
non-square `u`: then `p ∤ x`, and `p ∣ (k₀ / d) x + d` would give `u ≡ d ^ 2`. So there is a prime
`q > k₀` with all `(k₀ / d) q + d` prime, and `k₀ q` is good (its divisors are the `d` and the
`d q`), even, and has one more prime factor.
-/

namespace OMA.A293756

open Problem

lemma admissible {k p : ℕ} (hk : 0 < k) (heven : Even k) (hgood : Good k) (hp : p.Prime) :
    ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧
      ∀ d ∈ k.divisors, ¬ (p : ℤ) ∣ ((k / d : ℕ) : ℤ) * m + d := by
  by_cases hform : ∃ d ∈ k.divisors, p = d + k / d
  · obtain ⟨a, ha, he⟩ := hform
    have hd := Nat.dvd_of_mem_divisors ha
    have hpos := Nat.pos_of_mem_divisors ha
    have hquot := Nat.div_pos (Nat.le_of_dvd hk hd) hpos
    have hprod := Nat.div_mul_cancel hd
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : a = 1 := by omega
      simp [this] at he
      have : k = 1 := by omega
      simp [this] at heven
    have : Fact p.Prime := ⟨hp⟩
    have hunit : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, ← hprod, hp.dvd_mul]
      rintro (h | h)
      · have := Nat.le_of_dvd hquot h
        omega
      · have := Nat.le_of_dvd hpos h
        omega
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (-u / (k : ZMod p))
    have hmk := (eq_div_iff hunit).mp hm
    refine ⟨m, ?_, ?_⟩
    · intro h
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
      apply hu
      rw [show u = 0 by linear_combination hmk - (k : ZMod p) * hz]
      exact ⟨0, by simp⟩
    · intro d hd h
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hz
      have hkd : ((k / d : ℕ) : ZMod p) * d = k := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
      apply hu
      refine ⟨(d : ZMod p), ?_⟩
      linear_combination -(d : ZMod p) * hz + (m : ZMod p) * hkd + hmk
  · refine ⟨1, ?_, ?_⟩
    · exact_mod_cast hp.not_dvd_one
    · intro d hd h
      rw [mul_one] at h
      have hh : p ∣ k / d + d := by exact_mod_cast h
      rw [add_comm] at hh
      exact hform ⟨d, hd, (Nat.prime_dvd_prime_iff_eq hp (hgood d hd)).mp hh⟩

lemma step (hK : KTuple) (k : ℕ) (hk : 0 < k) (heven : Even k) (hgood : Good k) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ ∀ d ∈ k.divisors, (k / d * q + d).Prime := by
  let l := k.divisors.toList
  let c : Fin (l.length + 1) → ℤ := Fin.cons (1 : ℤ) (fun j => ((k / l.get j : ℕ) : ℤ))
  let b : Fin (l.length + 1) → ℤ := Fin.cons (0 : ℤ) (fun j => (l.get j : ℤ))
  have mem (j : Fin l.length) : l.get j ∈ k.divisors := Finset.mem_toList.mp (List.get_mem l j)
  have pos : ∀ i, 1 ≤ c i := by
    refine Fin.cases (by simp [c]) (fun j => ?_)
    simp only [c, Fin.cons_succ]
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors (mem j))) (Nat.pos_of_mem_divisors (mem j))
  have loc : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * m + b i) := by
    intro p hp
    obtain ⟨m, hm, hd⟩ := admissible hk heven hgood hp
    refine ⟨m, fun h => ?_⟩
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hp) _).mp h
    revert hi
    exact Fin.cases (by simpa [c, b] using hm) (fun j => by simpa [c, b] using hd _ (mem j)) i
  obtain ⟨q, hq, hlt⟩ := (hK _ c b pos loc).exists_gt k
  refine ⟨q, by simpa [c, b] using (hq 0).2, hlt, ?_⟩
  intro d hd
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (show d ∈ l from Finset.mem_toList.mpr hd)
  simpa only [c, b, Fin.cons_succ, ← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast] using (hq j.succ).2

lemma good_mul {k₀ q : ℕ} (hk0 : 0 < k₀) (hq : q.Prime)
    (hstep : ∀ d ∈ k₀.divisors, (k₀ / d * q + d).Prime) : Good (k₀ * q) := by
  intro e he
  have hek : e ∣ k₀ * q := Nat.dvd_of_mem_divisors he
  by_cases hqe : q ∣ e
  · obtain ⟨d', rfl⟩ := hqe
    have hd' : d' ∣ k₀ := by
      rw [mul_comm k₀ q] at hek
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos hek
    have e1 : k₀ * q / (q * d') = k₀ / d' := by
      rw [mul_comm q d']
      exact Nat.mul_div_mul_right k₀ d' hq.pos
    rw [e1]
    have h := hstep (k₀ / d') (Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hd', hk0.ne'⟩)
    rw [Nat.div_div_self hd' hk0.ne'] at h
    rw [mul_comm q d']
    exact h
  · have hcop : Nat.Coprime e q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hqe).symm
    have hek' : e ∣ k₀ := hcop.dvd_of_dvd_mul_right hek
    have e1 : k₀ * q / e = q * (k₀ / e) := by
      rw [mul_comm k₀ q]
      exact Nat.mul_div_assoc q hek'
    rw [e1]
    have h := hstep e (Nat.mem_divisors.2 ⟨hek', hk0.ne'⟩)
    rw [add_comm, mul_comm]
    exact h

lemma main_pos (hK : KTuple) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ Even k ∧ k.primeFactors.card = n + 1 ∧ Good k := by
  induction n with
  | zero =>
    refine ⟨2, by norm_num, by decide, by simp [Nat.prime_two.primeFactors], ?_⟩
    norm_num [Good, Nat.prime_two.divisors]
  | succ n ih =>
    obtain ⟨k₀, hk0, heven, hcard, hgood⟩ := ih
    obtain ⟨q, hq, hqk, hstep⟩ := step hK k₀ hk0 heven hgood
    refine ⟨k₀ * q, Nat.mul_pos hk0 hq.pos, heven.mul_right q, ?_, good_mul hk0 hq hstep⟩
    have hq_not : q ∉ k₀.primeFactors := by
      intro h
      have h1 := Nat.le_of_dvd hk0 (Nat.dvd_of_mem_primeFactors h)
      omega
    rw [Nat.primeFactors_mul hk0.ne' hq.ne_zero, hq.primeFactors,
      Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hq_not),
      Finset.card_singleton, hcard]

end OMA.A293756

open Problem OMA.A293756 in
theorem solution : KTuple → ∀ n : ℕ, ∃ k : ℕ, k.primeFactors.card = n ∧ Good k := by
  intro hK n
  cases n with
  | zero => exact ⟨1, by simp, by norm_num [Good]⟩
  | succ m =>
    obtain ⟨k, -, -, hcard, hgood⟩ := main_pos hK m
    exact ⟨k, hcard, hgood⟩
