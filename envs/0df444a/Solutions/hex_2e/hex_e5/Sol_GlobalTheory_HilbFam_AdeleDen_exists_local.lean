-- Prove2me | solution 1 for GlobalTheory.HilbFam.AdeleDen.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:02:49.008727+00:00
-- url     : https://prove2.me/submissions/d96547f6-2585-493e-b23d-325c8b3fc82c

import Mathlib
set_option maxHeartbeats 400000

open NumberField UpperHalfPlane
open scoped Classical MatrixGroups nonZeroDivisors
open IsDedekindDomain

theorem solution {E : Type} [Field E] [NumberField E] {l : ℕ} (hl : l.Prime)
    (w : HeightOneSpectrum (𝓞 E)) (hw : (l : 𝓞 E) ∉ w.asIdeal) (x : w.adicCompletion E) :
    ∃ m : ℕ, ¬ l ∣ m ∧ Valued.v ((m : w.adicCompletion E) * x) ≤ 1 := by
  -- a rational prime p lying in w
  have hP : w.asIdeal.IsPrime := w.isPrime
  have hne : w.asIdeal.under ℤ ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int (Ideal.under ℤ w.asIdeal)
  have hpr : (w.asIdeal.under ℤ).IsPrime := inferInstance
  set q := Submodule.IsPrincipal.generator (w.asIdeal.under ℤ) with hq
  have hqprime : Prime q := by
    have hq0 : q ≠ 0 := by
      intro h; apply hne
      rw [← Ideal.span_singleton_generator (w.asIdeal.under ℤ), ← hq, h]; simp
    rw [← Ideal.span_singleton_prime hq0, hq, Ideal.span_singleton_generator]; exact hpr
  have hqmem : q ∈ w.asIdeal.under ℤ := Submodule.IsPrincipal.generator_mem _
  have hp : q.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hqprime
  have h1 : ((q : ℤ) : 𝓞 E) ∈ w.asIdeal := by simpa [Ideal.under] using hqmem
  have h2 : ((q.natAbs : ℕ) : 𝓞 E) ∈ w.asIdeal := by
    rcases Int.natAbs_eq q with h | h
    · rw [h] at h1; simpa using h1
    · rw [h] at h1; simpa using h1
  set p := q.natAbs with hpdef
  have hpl : p ≠ l := fun h => hw (h ▸ h2)
  -- valuation of p is < 1
  have hv : Valued.v ((p : w.adicCompletion E)) < 1 := by
    have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := E) w (p : 𝓞 E)
    rw [← map_natCast (algebraMap (𝓞 E) (w.adicCompletion E)) p]
    refine lt_of_eq_of_lt h ?_
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 h2
  -- order lemma in the value group
  have key : ∀ (a b : WithZero (Multiplicative ℤ)), b < 1 → ∃ k : ℕ, b ^ k * a ≤ 1 := by
    intro a b hb
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    by_cases hb0 : b = 0
    · exact ⟨1, by simp [hb0]⟩
    obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
    obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb0
    have hb' : b' < 1 := by exact_mod_cast hb
    refine ⟨(Multiplicative.toAdd a').toNat, ?_⟩
    have h1 : Multiplicative.toAdd b' < 0 := by
      have := hb'
      rwa [← Multiplicative.toAdd_lt, toAdd_one] at this
    have : (b' ^ (Multiplicative.toAdd a').toNat * a') ≤ 1 := by
      rw [← Multiplicative.toAdd_le, toAdd_mul, toAdd_pow, toAdd_one]
      simp only [nsmul_eq_mul]
      have := Int.self_le_toNat (Multiplicative.toAdd a')
      nlinarith
    exact_mod_cast this
  obtain ⟨k, hk⟩ := key (Valued.v x) _ hv
  refine ⟨p ^ k, ?_, ?_⟩
  · intro hd
    exact hpl ((Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow hd)).symm
  · rw [map_mul]
    push_cast
    rw [map_pow]
    exact hk

