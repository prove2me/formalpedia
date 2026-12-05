-- Prove2me | Definitions.hex_d4.hex_4e.Def_WeilConjectures_ArtinApprox_Tougeron
-- name    : WeilConjectures_ArtinApprox_Tougeron
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:25:23.788622+00:00
-- url     : https://prove2.me/theorems/d44e12ad-af8e-43a5-81e9-a7923a2f1f39
-- title:
--   Taylor expansions of polynomial maps and adjugate identities used in Tougeron's implicit function lemma
-- statement:
--   - (Taylor at order one) For two $R$-algebra maps $\alpha,\beta:R[X_j]_{j\in\sigma}\to S$ ($\sigma$ finite) congruent on the variables modulo an ideal $I$, and every polynomial $p$: $\alpha(p)-\beta(p)-\sum_j\beta(\partial_jp)\,(\alpha(X_j)-\beta(X_j))\in I^2$.
--   - If $q\in Q^2$ for an ideal $Q$ of a polynomial ring, every partial derivative of $q$ lies in $Q$.
--   - For a square matrix $M$ over $R$: $\sum_l M_{il}\sum_k\operatorname{adj}(M)_{lk}X_k=\det(M)\,X_i$ in $R[X_1,\dots,X_h]$.
--   - Partial derivatives and evaluation commute with partial substitution $X_t\mapsto x_t$ of some variables.
--
--   These are the algebraic identities behind Tougeron's lemma in a henselian local ring (the lemma itself is proved in a separate file).
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Taylor expansions of polynomial maps and adjugate identities used in Tougeron's implicit function lemma -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Tougeron

open MvPolynomial IsLocalRing

universe u

theorem taylor_sub_mem_sq {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    [DecidableEq σ]
    (α β : MvPolynomial σ R →ₐ[R] S) (I : Ideal S) (h : ∀ j, α (X j) - β (X j) ∈ I)
    (p : MvPolynomial σ R) :
    α p - β p - ∑ j, β (pderiv j p) * (α (X j) - β (X j)) ∈ I ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : α (p + q) - β (p + q) - ∑ j, β (pderiv j (p + q)) * (α (X j) - β (X j)) =
        (α p - β p - ∑ j, β (pderiv j p) * (α (X j) - β (X j))) +
        (α q - β q - ∑ j, β (pderiv j q) * (α (X j) - β (X j))) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p k hp =>
    set D := ∑ j, β (pderiv j p) * (α (X j) - β (X j)) with hD
    have hDI : D ∈ I := Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (h j)
    have hs : ∑ j, β (pderiv j (p * X k)) * (α (X j) - β (X j)) =
        D * β (X k) + β p * (α (X k) - β (X k)) := by
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, map_add, map_mul, add_mul,
        Finset.sum_add_distrib, hD, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · simp [Pi.single_apply]
    have e : α (p * X k) - β (p * X k) - ∑ j, β (pderiv j (p * X k)) * (α (X j) - β (X j)) =
        D * (α (X k) - β (X k)) + (α p - β p - D) * α (X k) := by
      rw [hs, map_mul, map_mul]; ring
    rw [e, pow_two]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hDI (h k)) (Ideal.mul_mem_right _ _ (pow_two I ▸ hp))

theorem pderiv_mem_of_mem_sq {R τ : Type*} [CommRing R] (Q : Ideal (MvPolynomial τ R)) (b : τ)
    {q : MvPolynomial τ R} (hq : q ∈ Q ^ 2) : pderiv b q ∈ Q := by
  rw [pow_two] at hq
  refine Submodule.mul_induction_on hq (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Q.add_mem (Q.mul_mem_right _ hx) (Q.mul_mem_right _ hy)
  · rw [map_add]; exact Q.add_mem hx hy

theorem sum_C_mul_adjugate {R : Type*} [CommRing R] {h : ℕ} (M : Matrix (Fin h) (Fin h) R)
    (i : Fin h) :
    ∑ l, C (M i l) * ∑ k, C (M.adjugate l k) * (X k : MvPolynomial (Fin h) R) =
      C M.det * X i := by
  have e : ∑ l, C (M i l) * ∑ k, C (M.adjugate l k) * (X k : MvPolynomial (Fin h) R) =
      ∑ k, C ((M * M.adjugate) i k) * X k := by
    simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [e, Matrix.mul_adjugate]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem pderiv_aeval_sumElim {A R ι σ : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (x : ι → R) (j : σ) (p : MvPolynomial (ι ⊕ σ) A) :
    pderiv j (aeval (Sum.elim (fun t ↦ C (x t)) X) p : MvPolynomial σ R) =
      aeval (Sum.elim (fun t ↦ C (x t)) X) (pderiv (Sum.inr j) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero]
    rw [MvPolynomial.algebraMap_apply, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, aeval_X, pderiv_X]
    congr 1
    cases v with
    | inl t => simp
    | inr j' =>
      simp only [Sum.elim_inr, pderiv_X, Pi.single_apply, Sum.inr.injEq]
      split_ifs <;> simp

theorem eval_aeval_sumElim {A R ι σ : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (x : ι → R) (y : σ → R) (p : MvPolynomial (ι ⊕ σ) A) :
    eval y (aeval (Sum.elim (fun t ↦ C (x t)) X) p : MvPolynomial σ R) =
      aeval (Sum.elim x y) p := by
  have e : ((aeval y : MvPolynomial σ R →ₐ[R] R).restrictScalars A).comp
      (aeval (Sum.elim (fun t ↦ C (x t)) X)) = aeval (Sum.elim x y) :=
    MvPolynomial.algHom_ext fun v ↦ by cases v <;> simp
  rw [← e, ← coe_aeval_eq_eval]
  rfl

end WeilConjectures.ArtinApprox.Tougeron


