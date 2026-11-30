-- Prove2me | solution 1 for XerothNullConeChecks.thermal_band_dimension_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:40:16.86323+00:00
-- url     : https://prove2.me/submissions/04018608-c9bf-44d4-9960-56857247af9b

import Mathlib

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} (e : HilbertBasis ι ℂ H)
    (β Λ Z : ℝ) (hβ : 0 < β) (hΛ : 0 ≤ Λ) (T : H →L[ℂ] H)
    (floor : ∀ i, Real.exp (-(β * Λ)) ≤ (inner ℂ (e i) (T (e i))).re)
    (traceBound : ∀ P : Finset ι, (∑ i ∈ P, (inner ℂ (e i) (T (e i))).re) ≤ Z) :
    FiniteDimensional ℂ H ∧ (Module.finrank ℂ H : ℝ) ≤ Real.exp (β * Λ) * Z := by
  classical
  have cardBound (P : Finset ι) : (P.card : ℝ) ≤ Real.exp (β * Λ) * Z := by
    have h := (Finset.sum_le_sum (s := P) (fun i _ => floor i)).trans (traceBound P)
    rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg] at h
    calc (P.card : ℝ) = Real.exp (β * Λ) * ((P.card : ℝ) * (Real.exp (β * Λ))⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  haveI : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    haveI := hinf
    obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ι (⌈Real.exp (β * Λ) * Z⌉₊ + 1)
    have h := cardBound P
    rw [hP] at h
    push_cast at h
    linarith [Nat.le_ceil (Real.exp (β * Λ) * Z)]
  letI := Fintype.ofFinite ι
  haveI : FiniteDimensional ℂ H := Module.Finite.of_basis e.toOrthonormalBasis.toBasis
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_eq_card_basis e.toOrthonormalBasis.toBasis]
  simpa using cardBound Finset.univ
#print axioms solution
