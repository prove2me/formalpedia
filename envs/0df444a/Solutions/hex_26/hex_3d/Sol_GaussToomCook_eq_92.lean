-- Prove2me | solution 1 for GaussToomCook.eq_92
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:43:06.103894+00:00
-- url     : https://prove2.me/submissions/a943065e-468b-416c-b14b-b276e74d1022

import Mathlib

open Finset

theorem w14_GaussToomCook_eq_92_aff {S : Type*} [CommRing S] {n : ℕ} (x : Fin n → S)
    (J : Fin n → ℕ) :
    (Matrix.vandermonde x).det ∣
      (Matrix.of fun t c => x t ^ J c : Matrix (Fin n) (Fin n) S).det := by
  classical
  set F : Polynomial S := ∏ t, (Polynomial.X - Polynomial.C (x t)) with hF
  have hmon : F.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)
  have hroot : ∀ t, F.eval (x t) = 0 := by
    intro t
    rw [hF, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (mem_univ t) (by simp)
  let M : Matrix (Fin n) (Fin n) S :=
    Matrix.of fun i c => ((Polynomial.X ^ J c : Polynomial S) %ₘ F).coeff i
  have key : (Matrix.of fun t c => x t ^ J c : Matrix (Fin n) (Fin n) S)
      = Matrix.vandermonde x * M := by
    ext t c
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have hn : 0 < n := t.pos
    have hdeg : F.natDegree = n := by
      rw [hF, Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)]
      simp
    have hF1 : F ≠ 1 := by
      intro h
      rw [h] at hdeg
      simp at hdeg
      omega
    have h1 : (x t) ^ J c = ((Polynomial.X ^ J c : Polynomial S) %ₘ F).eval (x t) := by
      have := congrArg (Polynomial.eval (x t))
        (Polynomial.modByMonic_add_div (Polynomial.X ^ J c : Polynomial S) F)
      simp [hroot t] at this
      exact this.symm
    have h2 : ((Polynomial.X ^ J c : Polynomial S) %ₘ F).natDegree < n := by
      have := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ J c : Polynomial S) hmon hF1
      omega
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, M]
    rw [h1, Polynomial.eval_eq_sum_range' h2, ← Fin.sum_univ_eq_sum_range
      (fun i => ((Polynomial.X ^ J c : Polynomial S) %ₘ F).coeff i * x t ^ i) n]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [key, Matrix.det_mul]
  exact Dvd.intro _ rfl

theorem w14_GaussToomCook_eq_92_univ {n : ℕ} (J : Fin n → ℕ) (D : ℕ) (hJD : ∀ c, J c ≤ D) :
    (Matrix.projVandermonde
        (fun t => (MvPolynomial.X (Sum.inl t) : MvPolynomial (Fin n ⊕ Fin n) ℤ))
        (fun t => (MvPolynomial.X (Sum.inr t) : MvPolynomial (Fin n ⊕ Fin n) ℤ))).det ∣
      (Matrix.of fun t c =>
        (MvPolynomial.X (Sum.inl t) : MvPolynomial (Fin n ⊕ Fin n) ℤ) ^ J c *
          (MvPolynomial.X (Sum.inr t)) ^ (D - J c) :
        Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℤ)).det := by
  classical
  set V : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ := fun t => MvPolynomial.X (Sum.inl t) with hV
  set W : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ := fun t => MvPolynomial.X (Sum.inr t) with hW
  set pv := (Matrix.projVandermonde V W).det with hpv
  set T : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℤ) :=
    Matrix.of fun t c => V t ^ J c * W t ^ (D - J c) with hT
  change pv ∣ T.det
  -- cancellation predicate
  let Good : MvPolynomial (Fin n ⊕ Fin n) ℤ → Prop := fun m => ∀ b q, m * b = pv * q → pv ∣ b
  have good_one : Good 1 := fun b q h => ⟨q, by simpa using h⟩
  have good_mul : ∀ a b, Good a → Good b → Good (a * b) := by
    intro a b ha hb c q h
    obtain ⟨q', hq'⟩ := ha (b * c) q (by rw [← h]; ring)
    exact hb c q' hq'
  have good_pow : ∀ a, Good a → ∀ k : ℕ, Good (a ^ k) := by
    intro a ha k
    induction k with
    | zero => simpa using good_one
    | succ k ih => rw [pow_succ]; exact good_mul _ _ ih ha
  have good_W : ∀ t, Good (W t) := by
    intro t b q h
    have hp : Prime (W t) := MvPolynomial.X_prime
    have hnd : ¬ W t ∣ pv := by
      intro hd
      rw [hpv, Matrix.det_projVandermonde] at hd
      obtain ⟨i, -, hd⟩ := (Prime.dvd_finsetProd_iff hp _).1 hd
      obtain ⟨j, hj, hd⟩ := (Prime.dvd_finsetProd_iff hp _).1 hd
      have hij : i < j := Finset.mem_Ioi.1 hj
      let e : MvPolynomial (Fin n ⊕ Fin n) ℤ →+* ℤ :=
        MvPolynomial.eval (Sum.elim (fun i : Fin n => ((i : ℕ) : ℤ) + 1)
          (fun s : Fin n => if s = t then 0 else 1))
      have he := map_dvd e hd
      simp only [e, hV, hW, map_sub, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
        if_true, zero_dvd_iff] at he
      have hij' : (i : ℕ) < (j : ℕ) := hij
      have hne : i ≠ j := ne_of_lt hij
      by_cases h1 : i = t
      · have h2 : j ≠ t := fun h => hne (h1.trans h.symm)
        simp [h1, h2] at he
        omega
      · by_cases h2 : j = t
        · simp [h1, h2] at he
          omega
        · simp [h1, h2] at he
          omega
    have hdq : W t ∣ pv * q := ⟨b, h.symm⟩
    obtain ⟨q', rfl⟩ := (hp.dvd_or_dvd hdq).resolve_left hnd
    refine ⟨q', mul_left_cancel₀ hp.ne_zero ?_⟩
    rw [h]; ring
  set Pi : MvPolynomial (Fin n ⊕ Fin n) ℤ := ∏ t, W t with hPi
  have good_Pi : Good Pi := Finset.prod_induction _ Good good_mul good_one (fun t _ => good_W t)
  set Wc : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ := fun t => ∏ s ∈ univ.erase t, W s with hWc
  have hWWc : ∀ t, W t * Wc t = Pi := fun t => Finset.mul_prod_erase univ W (mem_univ t)
  set x : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ := fun t => V t * Wc t with hx
  set N1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℤ) :=
    Matrix.of fun t c => x t ^ J c with hN1
  have hmat : Matrix.diagonal (fun t => W t ^ D) * N1 = T * Matrix.diagonal (fun c => Pi ^ J c) := by
    ext t c
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [hN1, hT, Matrix.of_apply, hx]
    have hD : W t ^ D = W t ^ J c * W t ^ (D - J c) := by
      rw [← pow_add]; congr 1; have := hJD c; omega
    rw [hD, ← hWWc t]
    ring
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet
  have hvand : pv ∣ (Matrix.vandermonde x).det := by
    rw [hpv, Matrix.det_projVandermonde, Matrix.det_vandermonde]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => Finset.prod_dvd_prod_of_dvd _ _ ?_)
    intro j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.1 hj)
    refine ⟨∏ s ∈ (univ.erase i).erase j, W s, ?_⟩
    have h1 : Wc i = W j * ∏ s ∈ (univ.erase i).erase j, W s :=
      (Finset.mul_prod_erase (univ.erase i) W (by simp [hij.symm])).symm
    have h2 : Wc j = W i * ∏ s ∈ (univ.erase i).erase j, W s := by
      rw [Finset.erase_right_comm]
      exact (Finset.mul_prod_erase (univ.erase j) W (by simp [hij])).symm
    simp only [hx]
    rw [h1, h2]; ring
  obtain ⟨q, hq⟩ := hvand.trans (w14_GaussToomCook_eq_92_aff x J)
  have hgood : Good (∏ c, Pi ^ J c) :=
    Finset.prod_induction _ Good good_mul good_one (fun c _ => good_pow _ good_Pi _)
  refine hgood T.det ((∏ t, W t ^ D) * q) ?_
  change (∏ t, W t ^ D) * N1.det = T.det * ∏ c, Pi ^ J c at hdet
  rw [mul_comm, ← hdet, hq]; ring

theorem solution {R : Type*} [CommRing R] {n : ℕ} (v w : Fin n → R) (J : Fin n → ℕ)
    (hJ : StrictMono J) (D : ℕ) (hJD : ∀ c, J c ≤ D) :
    (Matrix.projVandermonde v w).det ∣
      (Matrix.of fun t c => v t ^ J c * w t ^ (D - J c) : Matrix (Fin n) (Fin n) R).det := by
  have h := w14_GaussToomCook_eq_92_univ J D hJD
  let φ : MvPolynomial (Fin n ⊕ Fin n) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim v w)
  have h2 := map_dvd φ h
  rw [RingHom.map_det, RingHom.map_det] at h2
  convert h2 using 2
  · ext i j
    simp [Matrix.projVandermonde_apply, φ]
  · ext i j
    simp [φ]
