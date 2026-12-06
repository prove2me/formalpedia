-- Prove2me | Definitions.hex_b8.hex_e4.Def_WeilConjectures_InverseRoots
-- name    : WeilConjectures_InverseRoots
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:32.400549+00:00
-- url     : https://prove2.me/theorems/b8e476db-b1e6-5124-8be3-079650975042
-- title:
--   Inverse roots of a polynomial with constant term one, and the functional equation symmetry
-- statement:
--   For polynomials over a field $K$ (reversal $p\mapsto p^{\mathrm{rev}}=X^{\deg p}p(1/X)$, compatible with injective maps, products and $X-a\mapsto1-aX$):
--   - if $p(0)=1$, $p^{\mathrm{rev}}$ is monic, and over an algebraically closed field $p=\prod(1-aX)$ over the roots $a$ of $p^{\mathrm{rev}}$ (the inverse roots), which are nonzero; the roots of $p$ are their inverses;
--   - if moreover $\deg p\le2g$ and the coefficients satisfy $p_{2g-i}q^i=q^gp_i$ ($q\ne0$), then $\deg p=2g$, $p^{\mathrm{rev}}(X)=q^g\,p(X/q)$, the inverse roots are stable under $a\mapsto q/a$, and $p(1/(qt))=q^{-g}t^{-2g}p(t)$.
-- source:
--   Auxiliary material of this formalization (polynomials), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Inverse roots of a polynomial with constant term one, and the functional equation symmetry -/

open Polynomial

namespace WeilConjectures
section Reverse

variable {R S : Type*} [Semiring R] [Semiring S]

theorem reverse_map_of_injective (f : R →+* S) (hf : Function.Injective f) (p : R[X]) :
    (p.map f).reverse = p.reverse.map f := by
  ext n
  simp [coeff_reverse, coeff_map, natDegree_map_eq_of_injective hf]

theorem reverse_reverse_of_coeff_zero_ne_zero {p : R[X]} (h : p.coeff 0 ≠ 0) :
    p.reverse.reverse = p := by
  have ht : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (.inr h)
  have hd : p.reverse.natDegree = p.natDegree := by
    rw [reverse_natDegree, ht, Nat.sub_zero]
  ext n
  rw [coeff_reverse, hd, coeff_reverse, revAt_invol]

theorem reverse_one' : (1 : R[X]).reverse = 1 := by
  ext n
  rw [coeff_reverse, natDegree_one]
  rcases n with _ | n <;> simp [revAt]

end Reverse

section Field

variable {K : Type*} [Field K]

theorem reverse_X_sub_C (a : K) : (X - C a).reverse = 1 - C a * X := by
  rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_C]
  have hX : reflect 1 (X : K[X]) = 1 := by
    have := reflect_monomial (R := K) 1 1
    rwa [pow_one, revAt_le le_rfl, Nat.sub_self, pow_zero] at this
  rw [hX, pow_one]

theorem reverse_multiset_prod (s : Multiset K[X]) :
    s.prod.reverse = (s.map reverse).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [reverse_one']
  | cons a s ih => rw [Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons,
      Multiset.prod_cons]

theorem monic_reverse_of_coeff_zero_eq_one {p : K[X]} (h0 : p.coeff 0 = 1) : p.reverse.Monic := by
  rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (by simp [h0]), h0]

theorem eq_prod_one_sub_C_mul_X [IsAlgClosed K] {p : K[X]} (h0 : p.coeff 0 = 1) :
    p = (p.reverse.roots.map fun a ↦ 1 - C a * X).prod := by
  have hsplit : (p.reverse.roots.map fun a ↦ X - C a).prod = p.reverse :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_reverse_of_coeff_zero_eq_one h0)
      IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← reverse_reverse_of_coeff_zero_ne_zero (p := p) (by simp [h0]), ← hsplit]
  rw [reverse_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ ↦ reverse_X_sub_C a

theorem ne_zero_of_mem_roots_reverse {p : K[X]} (hp : p ≠ 0) {a : K}
    (ha : a ∈ p.reverse.roots) : a ≠ 0 := by
  rintro rfl
  have h := (mem_roots (by simpa [reverse_eq_zero] using hp)).mp ha
  rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_zero_reverse] at h
  exact hp (leadingCoeff_eq_zero.mp h)

theorem roots_eq_map_inv_roots_reverse [IsAlgClosed K] {p : K[X]} (h0 : p.coeff 0 = 1) :
    p.roots = p.reverse.roots.map (·⁻¹) := by
  have hp : p ≠ 0 := fun h ↦ by simp [h] at h0
  have hfac := eq_prod_one_sub_C_mul_X h0
  have hlin : ∀ a ∈ p.reverse.roots,
      (1 - C a * X : K[X]) = C (-a) * X - C (-1) := by
    intro a _
    simp only [C_neg, C_1]
    ring
  conv_lhs => rw [hfac, Multiset.map_congr rfl hlin]
  rw [roots_multiset_prod, Multiset.bind_map]
  · refine (Multiset.bind_congr fun a ha ↦ ?_).trans (Multiset.bind_singleton _ _)
    rw [roots_C_mul_X_sub_C _ (neg_ne_zero.mpr (ne_zero_of_mem_roots_reverse hp ha))]
    simp
  · rw [Multiset.mem_map]
    rintro ⟨a, ha, h⟩
    have := congrArg (coeff · 1) h
    simp [coeff_one] at this
    exact ne_zero_of_mem_roots_reverse hp ha this

end Field

section FunctionalEquation

variable {K : Type*} [Field K] {p : K[X]} {q : K} {g : ℕ}

theorem natDegree_eq_of_symm (hq : q ≠ 0) (h0 : p.coeff 0 = 1) (hdeg : p.natDegree ≤ 2 * g)
    (hsymm : ∀ i ≤ 2 * g, p.coeff (2 * g - i) * q ^ i = q ^ g * p.coeff i) :
    p.natDegree = 2 * g := by
  refine le_antisymm hdeg (le_natDegree_of_ne_zero ?_)
  have := hsymm 0 (Nat.zero_le _)
  rw [Nat.sub_zero, pow_zero, mul_one, h0, mul_one] at this
  rw [this]
  exact pow_ne_zero _ hq

theorem reverse_eq_C_mul_comp (hq : q ≠ 0) (h0 : p.coeff 0 = 1) (hdeg : p.natDegree ≤ 2 * g)
    (hsymm : ∀ i ≤ 2 * g, p.coeff (2 * g - i) * q ^ i = q ^ g * p.coeff i) :
    p.reverse = C (q ^ g) * p.comp (C q⁻¹ * X) := by
  have hd := natDegree_eq_of_symm hq h0 hdeg hsymm
  ext i
  rw [coeff_reverse, hd, coeff_C_mul, comp_C_mul_X_coeff]
  by_cases hi : i ≤ 2 * g
  · rw [revAt_le hi, inv_pow, ← mul_assoc, ← hsymm i hi]
    field_simp
  · push Not at hi
    rw [← revAtFun_eq, revAtFun, if_neg (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem roots_reverse_map_div [IsAlgClosed K] (hq : q ≠ 0) (h0 : p.coeff 0 = 1)
    (hdeg : p.natDegree ≤ 2 * g)
    (hsymm : ∀ i ≤ 2 * g, p.coeff (2 * g - i) * q ^ i = q ^ g * p.coeff i) :
    p.reverse.roots.map (q / ·) = p.reverse.roots := by
  have hcomp : (p.comp (C q⁻¹ * X)).roots = p.roots.map (q * ·) := by
    have := roots_comp_C_mul_X_add_C p q⁻¹ 0 (isUnit_iff_ne_zero.mpr (inv_ne_zero hq))
    simpa [Ring.inverse_eq_inv'] using this
  conv_rhs => rw [reverse_eq_C_mul_comp hq h0 hdeg hsymm, roots_C_mul _ (pow_ne_zero _ hq),
    hcomp, roots_eq_map_inv_roots_reverse h0, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ ↦ by simp [div_eq_mul_inv]

theorem eval_inv_mul_eq (hq : q ≠ 0) (h0 : p.coeff 0 = 1) (hdeg : p.natDegree ≤ 2 * g)
    (hsymm : ∀ i ≤ 2 * g, p.coeff (2 * g - i) * q ^ i = q ^ g * p.coeff i) {t : K}
    (ht : t ≠ 0) :
    p.eval (q * t)⁻¹ = (q ^ g)⁻¹ * (t ^ (2 * g))⁻¹ * p.eval t := by
  have hd := natDegree_eq_of_symm hq h0 hdeg hsymm
  let := invertibleOfNonzero ht
  have h := eval₂_reverse_mul_pow (RingHom.id K) t p
  rw [invOf_eq_inv, reverse_eq_C_mul_comp hq h0 hdeg hsymm, hd] at h
  simp only [eval₂_id, eval_mul, eval_C, eval_comp, eval_X] at h
  rw [← h, mul_inv]
  field_simp

end FunctionalEquation

end WeilConjectures


