-- Prove2me | solution 1 for LoPopescuCC.Dilution.tensorPow_schmidt_products
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:41:39.827627+00:00
-- url     : https://prove2.me/submissions/8fdf4512-1f93-4089-b1d8-b995ad8648f5

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_4d.hex_5a.Def_LoPopescuCC_Dilution_tensorPowCut
import Definitions.hex_3a.hex_73.Def_LoPopescuCC_Dilution_productVec
import Definitions.hex_e5.hex_b2.Def_LoPopescuCC_Dilution_typeCount

open LoPopescuCC.Dilution

lemma prod_eq_prod_pow_typeCount {k N : ℕ} {M : Type*} [CommMonoid M] (f : Fin k → M)
    (x : Fin N → Fin k) : ∏ j, f (x j) = ∏ i, f i ^ typeCount x i := by
  rw [← Finset.prod_fiberwise Finset.univ x (fun j => f (x j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f i) (fun j hj => by simp at hj; simp [hj]),
    Finset.prod_const]
  rfl

lemma card_typeClass {k N : ℕ} (n : Fin k → ℕ) (hn : ∑ i, n i = N) :
    (Finset.univ.filter fun x : Fin N → Fin k => typeCount x = n).card =
      Nat.multinomial Finset.univ n := by
  classical
  have key := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin k))
    (fun i => (MvPolynomial.X i : MvPolynomial (Fin k) ℕ)) N
  have hL : (∑ i, (MvPolynomial.X i : MvPolynomial (Fin k) ℕ)) ^ N =
      ∑ x : Fin N → Fin k, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (typeCount x)) 1 := by
    rw [← Fin.prod_const, Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prod_eq_prod_pow_typeCount (fun i => (MvPolynomial.X i : MvPolynomial (Fin k) ℕ)) x,
      MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp
  have hR : ∀ m : Fin k → ℕ, (∏ i, (MvPolynomial.X i : MvPolynomial (Fin k) ℕ) ^ m i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
    intro m
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp
  rw [hL] at key
  have := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm n)) key
  simp only [hR, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    ← map_natCast (MvPolynomial.C (σ := Fin k) (R := ℕ))] at this
  simp only [EmbeddingLike.apply_eq_iff_eq, Finset.sum_boole, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_ite_eq'] at this
  simp only [Finset.mem_piAntidiag, Finset.mem_univ, ne_eq, 
    implies_true, and_true, hn, if_true] at this
  simpa using this

lemma inner_productVec {a : Type} [Fintype a] {k N : ℕ} (α : Fin k → EuclideanSpace ℂ a)
    (x y : Fin N → Fin k) :
    inner ℂ (productVec α x) (productVec α y) = ∏ j, inner ℂ (α (x j)) (α (y j)) := by
  simp only [PiLp.inner_apply, productVec, RCLike.inner_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]

lemma orthonormal_productVec {a : Type} [Fintype a] {k N : ℕ} (α : Fin k → EuclideanSpace ℂ a)
    (hα : Orthonormal ℂ α) : Orthonormal ℂ (fun x : Fin N → Fin k => productVec α x) := by
  classical
  rw [orthonormal_iff_ite] at hα ⊢
  intro x y
  rw [inner_productVec]
  simp only [hα]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem solution {a b : Type} [Fintype a] [Fintype b] {k : ℕ} (lam : Fin k → ℝ) (hlam : ∀ i, 0 ≤ lam i) (α : Fin k → EuclideanSpace ℂ a) (β : Fin k → EuclideanSpace ℂ b) (hα : Orthonormal ℂ α) (hβ : Orthonormal ℂ β) (ψ : EuclideanSpace ℂ (a × b)) (hψ : ψ = ∑ i, (Real.sqrt (lam i) : ℂ) • QAlgorithms.tensorVec (α i) (β i)) (N : ℕ) : Orthonormal ℂ (fun x : Fin N → Fin k => productVec α x) ∧ Orthonormal ℂ (fun x : Fin N → Fin k => productVec β x) ∧ tensorPowCut ψ N = ∑ x : Fin N → Fin k, ((∏ j, Real.sqrt (lam (x j)) : ℝ) : ℂ) • QAlgorithms.tensorVec (productVec α x) (productVec β x) ∧ (∀ x y : Fin N → Fin k, typeCount x = typeCount y → ∏ j, Real.sqrt (lam (x j)) = ∏ j, Real.sqrt (lam (y j))) ∧ ∀ n : Fin k → ℕ, ∑ i, n i = N → (Finset.univ.filter fun x : Fin N → Fin k => typeCount x = n).card = Nat.multinomial Finset.univ n := by
  refine ⟨orthonormal_productVec α hα, orthonormal_productVec β hβ, ?_, ?_, fun n hn => card_typeClass n hn⟩
  · subst hψ
    ext ⟨u, v⟩
    simp only [tensorPowCut, WildeQIT.EntManip.tensorPowVec, QAlgorithms.tensorVec, productVec,
      WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.toLp_apply]
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  · intro x y h
    rw [prod_eq_prod_pow_typeCount (fun i => Real.sqrt (lam i)) x,
      prod_eq_prod_pow_typeCount (fun i => Real.sqrt (lam i)) y, h]
