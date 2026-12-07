-- Prove2me | solution 1 for ApproxGKR.eq_C_5_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:05:40.787589+00:00
-- url     : https://prove2.me/submissions/e448de5a-1504-423f-a49e-ee69b8547079

import Mathlib
import Definitions.hex_15.hex_ad.Def_ApproxGKR_LayeredCircuit

open ApproxGKR

lemma approxGKR_root_eq_pow (h a : ℕ) :
    root h a = Complex.exp (2 * Real.pi * Complex.I / h) ^ a := by
  rw [root, ← Complex.exp_nat_mul]; congr 1; ring

lemma approxGKR_isPrimitiveRoot (h : ℕ) (hh : 1 ≤ h) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / h)) h :=
  Complex.isPrimitiveRoot_exp h (by omega)

lemma approxGKR_root_pow_h (h a : ℕ) (hh : 1 ≤ h) : root h a ^ h = 1 := by
  rw [approxGKR_root_eq_pow, pow_right_comm, (approxGKR_isPrimitiveRoot h hh).pow_eq_one, one_pow]

lemma approxGKR_root_ne_zero (h a : ℕ) : root h a ≠ 0 := Complex.exp_ne_zero _

lemma approxGKR_root_inj (h : ℕ) (hh : 1 ≤ h) (a a' : Fin h) (he : root h a.val = root h a'.val) :
    a = a' := by
  rw [approxGKR_root_eq_pow, approxGKR_root_eq_pow] at he
  exact Fin.ext ((approxGKR_isPrimitiveRoot h hh).pow_inj a.isLt a'.isLt he)

lemma approxGKR_lagrange_eval (h : ℕ) (hh : 1 ≤ h) (a a' : Fin h) :
    (lagrangeBasis h a).eval (root h a'.val) = if a = a' then 1 else 0 := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  simp only [lagrangeBasis, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X]
  set w := (root h a.val)⁻¹ * root h a'.val
  split_ifs with hae
  · subst hae
    have : w = 1 := inv_mul_cancel₀ (approxGKR_root_ne_zero _ _)
    rw [this]; simp [hh0]
  · have hw1 : w ≠ 1 := by
      intro hw
      apply hae
      apply approxGKR_root_inj h hh
      have := congrArg (fun x => root h a.val * x) hw
      simp only [w, ← mul_assoc, mul_inv_cancel₀ (approxGKR_root_ne_zero _ _), one_mul,
        mul_one] at this
      exact this.symm
    have hwh : w ^ h = 1 := by
      simp only [w, mul_pow, inv_pow, approxGKR_root_pow_h h _ hh, inv_one, one_mul]
    rw [geom_sum_eq hw1, hwh, sub_self, zero_div, mul_zero]

lemma approxGKR_eval_aeval_X {m : ℕ} (x : Fin m → ℂ) (j : Fin m) (p : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X j) p) = p.eval (x j) := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) (MvPolynomial.X j) p
  rw [MvPolynomial.aeval_X] at this
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact this.symm.trans (by rw [Polynomial.aeval_def, Polynomial.eval, Algebra.algebraMap_self])

lemma approxGKR_chi_eval (h m : ℕ) (hh : 1 ≤ h) (g g' : Fin m → Fin h) :
    MvPolynomial.eval (labelPoint g') (chi g) = if g = g' then 1 else 0 := by
  simp only [chi, map_prod, approxGKR_eval_aeval_X, labelPoint, approxGKR_lagrange_eval h hh]
  split_ifs with hg
  · subst hg; simp
  · obtain ⟨j, hj⟩ : ∃ j, g j ≠ g' j := by
      by_contra hc; push Not at hc; exact hg (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma approxGKR_extension_eval (h m : ℕ) (hh : 1 ≤ h) (f : (Fin m → Fin h) → ℂ)
    (g : Fin m → Fin h) : MvPolynomial.eval (labelPoint g) (extension f) = f g := by
  simp [extension, map_sum, approxGKR_chi_eval h m hh]
lemma approxGKR_eqMv_label (h : ℕ) (hh : 1 ≤ h) (m : ℕ) (ρ : Fin m → ℂ) (g : Fin m → Fin h) :
    MvPolynomial.eval (labelPoint g) (eqMv h ρ) = MvPolynomial.eval ρ (chi g) := by
  simp only [eqMv, chi, map_prod, map_sum, map_mul, MvPolynomial.eval_C, approxGKR_eval_aeval_X,
    labelPoint, approxGKR_lagrange_eval h hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]


lemma approxGKR_wire_sum (C : LayeredCircuit) (x : InputList) (ext : ExtFamily C) (i : ℕ)
    (hi : i < C.L)
    (hagree : ∀ (ty : GateType) (g : C.Label i) (u v : C.Label (i + 1)),
      MvPolynomial.eval (wirePoint C g u v) (ext i ty) = wire C i ty g u v)
    (g : C.Label i) :
    ∑ u : C.Label (i + 1), ∑ v : C.Label (i + 1),
        (MvPolynomial.eval (wirePoint C g u v) (ext i GateType.add) *
            (MvPolynomial.eval (labelPoint u) (Vt C x (i + 1)) +
              MvPolynomial.eval (labelPoint v) (Vt C x (i + 1))) +
          MvPolynomial.eval (wirePoint C g u v) (ext i GateType.mult) *
            (MvPolynomial.eval (labelPoint u) (Vt C x (i + 1)) *
              MvPolynomial.eval (labelPoint v) (Vt C x (i + 1)))) = value C x i g := by
  have hh : 1 ≤ C.h := Nat.one_le_two_pow
  simp only [hagree, Vt, approxGKR_extension_eval _ _ hh, wire]
  rw [value, dif_pos hi]
  rcases hgate : C.gate i g with ⟨ty, u0, v0⟩
  have key : ∀ (ty' : GateType) (u v : C.Label (i + 1)),
      (ty, u0, v0) = (ty', u, v) ↔ ty = ty' ∧ u = u0 ∧ v = v0 := by
    intro ty' u v; simp only [Prod.mk.injEq]; tauto
  cases ty <;> simp [key, ite_and, Finset.sum_ite_eq']

theorem solution (C : LayeredCircuit) (x : InputList) (ext : ExtFamily C) (i : ℕ)
    (hi : i < C.L)
    (hagree : ∀ (ty : GateType) (g : C.Label i) (u v : C.Label (i + 1)),
      MvPolynomial.eval (wirePoint C g u v) (ext i ty) = wire C i ty g u v)
    (ρ0 ρ1 : Fin (C.m i) → ℂ) (c0 c1 : ℂ) :
    (∀ g : C.Label i,
      ∑ u : C.Label (i + 1), ∑ v : C.Label (i + 1),
        (MvPolynomial.eval (wirePoint C g u v) (ext i GateType.add) *
            (MvPolynomial.eval (labelPoint u) (Vt C x (i + 1)) +
              MvPolynomial.eval (labelPoint v) (Vt C x (i + 1))) +
          MvPolynomial.eval (wirePoint C g u v) (ext i GateType.mult) *
            (MvPolynomial.eval (labelPoint u) (Vt C x (i + 1)) *
              MvPolynomial.eval (labelPoint v) (Vt C x (i + 1)))) = value C x i g) ∧
    c0 * MvPolynomial.eval ρ0 (Vt C x i) + c1 * MvPolynomial.eval ρ1 (Vt C x i) =
      ∑ g : C.Label i, ∑ u : C.Label (i + 1), ∑ v : C.Label (i + 1),
        MvPolynomial.eval (labelPoint g) (Psi C.h ρ0 ρ1 c0 c1) *
          (MvPolynomial.eval (wirePoint C g u v) (ext i GateType.add) *
              (MvPolynomial.eval (labelPoint u) (Vt C x (i + 1)) +
                MvPolynomial.eval (labelPoint v) (Vt C x (i + 1))) +
            MvPolynomial.eval (wirePoint C g u v) (ext i GateType.mult) *
              (MvPolynomial.eval (labelPoint u) (Vt C x (i + 1)) *
                MvPolynomial.eval (labelPoint v) (Vt C x (i + 1)))) := by
  have hh : 1 ≤ C.h := Nat.one_le_two_pow
  refine ⟨approxGKR_wire_sum C x ext i hi hagree, ?_⟩
  simp only [← Finset.mul_sum, approxGKR_wire_sum C x ext i hi hagree]
  simp only [Psi, map_add, map_mul, MvPolynomial.eval_C, approxGKR_eqMv_label _ hh, Vt, extension,
    map_sum, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun g _ => by ring
