-- Prove2me | solution 1 for HaoNing2026.fsx_cor17
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:04:19.660525+00:00
-- url     : https://prove2.me/submissions/d8c724a1-9461-44d3-a365-79b03eb5badd

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

open HaoNing2026

namespace HaoNingAux_cor17


theorem det_mul_perm {Z : Type*} [AddCommGroup Z] {k : ℕ} (χ : Fin k → AddChar Z ℂ)
    (a b : Fin k → Z) :
    charDet χ a * charPerm χ b =
      ∑ σ : Equiv.Perm (Fin k), (Matrix.of fun i l => χ i (a l + b (σ l))).det := by
  unfold charDet charPerm
  simp only [Matrix.det_apply, Matrix.permanent, Matrix.of_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.smul_sum, smul_mul_assoc, Finset.mul_sum]
  congr 1
  symm
  refine Fintype.sum_equiv ((Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulLeft π)) _ _
    (fun σ => ?_)
  simp only [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
  congr 1
  show ∏ i, χ (π i) (b (σ i)) = ∏ i, χ ((π * σ⁻¹) i) (b i)
  rw [← Equiv.prod_comp σ (fun i => χ ((π * σ⁻¹) i) (b i))]
  simp



theorem prop22 {Z : Type*} [AddCommGroup Z] {k : ℕ} (χ : Fin k → AddChar Z ℂ)
    (a b : Fin k → Z) (h : charDet χ a * charPerm χ b ≠ 0) : HasDistinctSums a b := by
  by_contra hnot
  apply h
  rw [det_mul_perm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hσ : ¬ Function.Injective (fun i => a i + b (σ i)) := fun hinj => hnot ⟨σ, hinj⟩
  rw [Function.Injective] at hσ
  push Not at hσ
  obtain ⟨i, j, hij, hne⟩ := hσ
  refine Matrix.det_zero_of_column_eq hne (fun r => ?_)
  simp only [Matrix.of_apply]
  exact congrArg (χ r) hij


/-- Part A: some choice of characters gives a nonzero determinant. -/
theorem exists_charDet_ne_zero {Z : Type*} [AddCommGroup Z] [Fintype Z] {k : ℕ} (a : Fin k → Z)
    (ha : Function.Injective a) : ∃ χ : Fin k → AddChar Z ℂ, charDet χ a ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have h1 : Matrix.det (fun i => ∑ ψ : AddChar Z ℂ, ψ (-a i) • (fun l => ψ (a l))) =
      ∑ r : Fin k → AddChar Z ℂ,
        Matrix.det (fun i => (r i) (-a i) • (fun l => (r i) (a l))) :=
    (Matrix.detRowAlternating (R := ℂ) (n := Fin k)).toMultilinearMap.map_sum
      (fun i (ψ : AddChar Z ℂ) => ψ (-a i) • (fun l => ψ (a l)))
  have h1' : Matrix.det (fun i => ∑ ψ : AddChar Z ℂ, ψ (-a i) • (fun l => ψ (a l))) = 0 := by
    rw [h1]
    refine Finset.sum_eq_zero fun r _ => ?_
    have h3 : Matrix.det (fun i => (r i) (-a i) • (fun l => (r i) (a l))) =
        (∏ i, (r i) (-a i)) • Matrix.det (fun i l => (r i) (a l)) :=
      (Matrix.detRowAlternating (R := ℂ) (n := Fin k)).toMultilinearMap.map_smul_univ
        (fun i => (r i) (-a i)) (fun i l => (r i) (a l))
    rw [h3]
    have h4 : Matrix.det (fun i l => (r i) (a l)) = 0 := hall r
    rw [h4, smul_zero]
  have h2 : (fun i => ∑ ψ : AddChar Z ℂ, ψ (-a i) • (fun l => ψ (a l))) =
      ((Fintype.card Z : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) := by
    funext i l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.one_apply]
    simp_rw [← AddChar.map_add_eq_mul]
    rw [AddChar.sum_apply_eq_ite]
    by_cases h : i = l
    · subst h
      simp
    · have hne : -a i + a l ≠ 0 := by
        intro h'
        rw [neg_add_eq_zero] at h'
        exact h (ha h')
      simp [h, hne]
  rw [h2, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h1'
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h1'

/-- Part B: for a `q`-group and `k < q` the permanent never vanishes. -/
theorem charPerm_ne_zero {Z : Type*} [AddCommGroup Z] [Fintype Z] (q n : ℕ) (hq : q.Prime)
    (hcard : Fintype.card Z = q ^ n) {k : ℕ} (hk : k < q) (χ : Fin k → AddChar Z ℂ)
    (b : Fin k → Z) : charPerm χ b ≠ 0 := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  have hN : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq.ne_zero
  haveI : NeZero (q ^ (n + 1)) := ⟨hN⟩
  have hζ := Complex.isPrimitiveRoot_exp (q ^ (n + 1)) hN
  have hroot : ∀ (ψ : AddChar Z ℂ) (x : Z), ψ x ^ (q ^ (n + 1)) = 1 := by
    intro ψ x
    have hx : (q ^ (n + 1)) • x = 0 := by
      rw [pow_succ, ← hcard, mul_comm, mul_nsmul, card_nsmul_eq_zero]
    rw [← AddChar.map_nsmul_eq_pow, hx, AddChar.map_zero_eq_one]
  have hterm : ∀ τ : Equiv.Perm (Fin k), ∃ e : ℕ,
      Complex.exp (2 * Real.pi * Complex.I / ((q ^ (n + 1) : ℕ) : ℂ)) ^ e =
        ∏ i, χ (τ i) (b i) := by
    intro τ
    have h1 : (∏ i, χ (τ i) (b i)) ^ (q ^ (n + 1)) = 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => hroot _ _
    obtain ⟨e, _, he⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨e, he⟩
  choose e he using hterm
  intro hzero
  have hper : charPerm χ b =
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / ((q ^ (n + 1) : ℕ) : ℂ)))
        (∑ τ : Equiv.Perm (Fin k), (Polynomial.X : Polynomial ℤ) ^ e τ) := by
    unfold charPerm
    simp only [Matrix.permanent, Matrix.of_apply, map_sum, map_pow, Polynomial.aeval_X, he]
  rw [hper] at hzero
  have hint : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / ((q ^ (n + 1) : ℕ) : ℂ))) :=
    hζ.isIntegral (Nat.pos_of_ne_zero hN)
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hzero
  rw [← Polynomial.cyclotomic_eq_minpoly hζ (Nat.pos_of_ne_zero hN)] at hdvd
  have hev := Polynomial.eval_dvd (x := (1 : ℤ)) hdvd
  rw [Polynomial.eval_one_cyclotomic_prime_pow] at hev
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hev
  have hdvd' : q ∣ k.factorial := by exact_mod_cast hev
  exact absurd ((hq.dvd_factorial).mp hdvd') (by omega)


theorem cor17 {Z : Type*} [AddCommGroup Z] [Fintype Z] (q n : ℕ) (hq : q.Prime)
    (hcard : Fintype.card Z = q ^ n) (k : ℕ) (hk : k < q) (a : Fin k → Z)
    (ha : Function.Injective a) (b : Fin k → Z) : HasDistinctSums a b := by
  obtain ⟨χ, hχ⟩ := exists_charDet_ne_zero a ha
  exact prop22 χ a b (mul_ne_zero hχ (charPerm_ne_zero q n hq hcard hk χ b))

end HaoNingAux_cor17

open HaoNingAux_cor17

theorem solution {Z : Type*} [AddCommGroup Z] [Fintype Z] (q n : ℕ) (hq : q.Prime)
    (hcard : Fintype.card Z = q ^ n) (k : ℕ) (hk : k < q) (a : Fin k → Z)
    (ha : Function.Injective a) (b : Fin k → Z) : HasDistinctSums a b :=
  cor17 q n hq hcard k hk a ha b
