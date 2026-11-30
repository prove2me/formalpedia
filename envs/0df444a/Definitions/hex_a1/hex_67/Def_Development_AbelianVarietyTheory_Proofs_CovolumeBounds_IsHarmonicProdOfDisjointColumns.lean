-- Prove2me | Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T19:36:10.061888+00:00
-- url     : https://prove2.me/theorems/a167f55f-7cc5-55b8-8e22-cb9774431db8
-- title:
--   Is Harmonic Prod Of Disjoint Columns
-- statement:
--   Definitions and structural lemmas for Is Harmonic Prod Of Disjoint Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
namespace GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
section Cross
variable [Fintype κ]
noncomputable def cross (t : T) (a : Fin p) (b : Fin q) (P Q : Poly R T p q κ) : Poly R T p q κ :=
  ∑ k : κ, pderiv (xVar t a k) P * pderiv (yVar t b k) Q
@[simp] theorem cross_C_left (t : T) (a : Fin p) (b : Fin q) (r : R) (Q : Poly R T p q κ) :
    cross t a b (C r) Q = 0 := by simp [cross]
@[simp] theorem cross_C_right (t : T) (a : Fin p) (b : Fin q) (r : R) (P : Poly R T p q κ) :
    cross t a b P (C r) = 0 := by simp [cross]
theorem pderiv_rowForm [DecidableEq T] (t t' : T) (r r' : Fin p ⊕ Fin q) (k : κ) (v : κ → R) :
    pderiv (t, r, k) (rowForm t' r' v : Poly R T p q κ) =
      if t' = t ∧ r' = r then C (v k) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [rowForm_apply, pderiv_X, Pi.single_apply]
  · rw [rowForm_apply, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [pderiv_C_mul, pderiv_X_of_ne, mul_zero]
    intro e
    simp only [Prod.mk.injEq] at e
    exact h ⟨e.1, e.2.1⟩
end Cross
section Perp
variable [Fintype κ] {ι ι' : Type*}
def formSet (ε : T → ι → κ → R) (φ : T → ι' → κ → R) : Set (Poly R T p q κ) :=
  {u | ∃ t a c, u = xForm t a (ε t c)} ∪ {u | ∃ t b d, u = yForm t b (φ t d)}
end Perp
section Columns
variable [Fintype κ]
end Columns
noncomputable def blockPoly (R : Type*) [CommRing R] [Fintype T] (c : T → Fin p → ℕ)
    (c' : T → Fin q → ℕ) (col : T → (i : Fin p) → Fin (i.val + 1) → κ)
    (col' : T → (i : Fin q) → Fin (i.val + 1) → κ) : Poly R T p q κ :=
  ∏ t : T, ((∏ i : Fin p, (Matrix.of fun a b : Fin (i.val + 1) =>
      (X (xVar t (lead i a) (col t i b)) : Poly R T p q κ)).det ^ c t i) *
    ∏ i : Fin q, (Matrix.of fun a b : Fin (i.val + 1) =>
      (X (yVar t (lead i a) (col' t i b)) : Poly R T p q κ)).det ^ c' t i)
section Subst
variable [Fintype κ] [Fintype κ']
theorem pderiv_xVar_colSubst (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (t : T) (a : Fin p)
    (l : κ') (P : Poly R T p q κ) :
    pderiv (xVar t a l) (colSubst A B P) =
      ∑ k : κ, A t k l • colSubst A B (pderiv (xVar t a k) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp [algHom_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ, smul_add, Finset.sum_add_distrib]
  | mul_X P v hP =>
    have : pderiv (xVar t a l) (colSubst A B (X v : Poly R T p q κ)) =
        ∑ k : κ, A t k l • colSubst A B (pderiv (xVar t a k) (X v : Poly R T p q κ)) := by
      obtain ⟨t', a' | b', k'⟩ := v
      · rw [colSubst_X_xVar, xForm, pderiv_rowForm]
        split_ifs with e
        · obtain ⟨rfl, e⟩ := e
          obtain rfl := Sum.inl_injective e
          rw [Finset.sum_eq_single k']
          · simp [smul_eq_C_mul]
          · intro k _ hk
            rw [pderiv_X_of_ne (by simp [hk.symm]), map_zero, smul_zero]
          · simp
        · refine (Finset.sum_eq_zero fun k _ => ?_).symm
          rw [pderiv_X_of_ne, map_zero, smul_zero]
          intro e'; simp only [Prod.mk.injEq] at e'; exact e ⟨e'.1, e'.2.1⟩
      · rw [colSubst_X_yVar, yForm, pderiv_rowForm, if_neg (by simp)]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        rw [pderiv_X_of_ne (by simp), map_zero, smul_zero]
    simp only [map_mul, pderiv_mul, map_add, hP, this, smul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
theorem pderiv_yVar_colSubst (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (t : T) (b : Fin q)
    (l : κ') (P : Poly R T p q κ) :
    pderiv (yVar t b l) (colSubst A B P) =
      ∑ k : κ, B t l k • colSubst A B (pderiv (yVar t b k) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp [algHom_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ, smul_add, Finset.sum_add_distrib]
  | mul_X P v hP =>
    have : pderiv (yVar t b l) (colSubst A B (X v : Poly R T p q κ)) =
        ∑ k : κ, B t l k • colSubst A B (pderiv (yVar t b k) (X v : Poly R T p q κ)) := by
      obtain ⟨t', a' | b', k'⟩ := v
      · rw [colSubst_X_xVar, xForm, pderiv_rowForm, if_neg (by simp)]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        rw [pderiv_X_of_ne (by simp), map_zero, smul_zero]
      · rw [colSubst_X_yVar, yForm, pderiv_rowForm]
        split_ifs with e
        · obtain ⟨rfl, e⟩ := e
          obtain rfl := Sum.inr_injective e
          rw [Finset.sum_eq_single k']
          · simp [smul_eq_C_mul]
          · intro k _ hk
            rw [pderiv_X_of_ne (by simp [hk.symm]), map_zero, smul_zero]
          · simp
        · refine (Finset.sum_eq_zero fun k _ => ?_).symm
          rw [pderiv_X_of_ne, map_zero, smul_zero]
          intro e'; simp only [Prod.mk.injEq] at e'; exact e ⟨e'.1, e'.2.1⟩
    simp only [map_mul, pderiv_mul, map_add, hP, this, smul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
theorem laplacian_colSubst (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) (t : T) (a : Fin p)
    (b : Fin q) (P : Poly R T p q κ) :
    laplacian t a b (colSubst A B P) = ∑ k : κ, ∑ k' : κ, (A t * B t) k k' •
      colSubst A B (pderiv (xVar t a k) (pderiv (yVar t b k') P)) := by
  simp only [laplacian_apply, pderiv_yVar_colSubst, map_sum, Derivation.map_smul,
    pderiv_xVar_colSubst, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
theorem laplacian_colSubst_of_mul_eq_one [DecidableEq κ] (A : T → Matrix κ κ' R)
    (B : T → Matrix κ' κ R) {t : T} (h : A t * B t = 1) (a : Fin p) (b : Fin q)
    (P : Poly R T p q κ) :
    laplacian t a b (colSubst A B P) = colSubst A B (laplacian t a b P) := by
  rw [laplacian_colSubst, h, laplacian_apply, map_sum]
  simp [Matrix.one_apply]
end Subst
section Action
variable [Fintype κ] [DecidableEq κ]
theorem laplacian_colAct (g : T → GL κ R) (t : T) (a : Fin p) (b : Fin q) (P : Poly R T p q κ) :
    laplacian t a b (colAct R T p q κ g P) = colAct R T p q κ g (laplacian t a b P) :=
  laplacian_colSubst_of_mul_eq_one _ _ (Units.inv_mul (g t)) a b P
theorem IsHarmonic.colAct (g : T → GL κ R) {P : Poly R T p q κ} (hP : IsHarmonic P) :
    IsHarmonic (colAct R T p q κ g P) := fun t a b => by
  rw [laplacian_colAct, hP, map_zero]
variable (R T p q κ) in

noncomputable def harmonicSubrep : Subrepresentation (colRep R T p q κ) where
  toSubmodule := harmonicSubmodule R T p q κ
  apply_mem_toSubmodule g _ hP := IsHarmonic.colAct g hP
end Action
example : blockPoly ℤ (fun (_ : Unit) (_ : Fin 1) => 2) (fun _ (_ : Fin 1) => 1)
    (fun _ _ _ => (0 : Fin 2)) (fun _ _ _ => 1) = X (xVar () 0 0) ^ 2 * X (yVar () 0 1) := by
  simp [blockPoly]
end GlobalTheory.Harm


