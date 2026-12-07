-- Prove2me | Definitions.hex_9d.hex_5b.Def_WeilConjectures_CurveTrace_TwistFiniteConstantField
-- name    : WeilConjectures_CurveTrace_TwistFiniteConstantField
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:13.011265+00:00
-- url     : https://prove2.me/theorems/9d5b5cc7-b0e0-520f-96fc-0708889ef321
-- title:
--   Finite subfields of an algebraically closed field of characteristic p as fixed fields of Frobenius powers
-- statement:
--   Let $K$ be algebraically closed of characteristic $p$. For $d\in\mathbb N$, `finiteConstantSubfield K p d` is the subfield $\{x:x^{p^d}=x\}$; for $d>0$ it is the set of roots of $X^{p^d}-X$, finite with $p^d$ elements. If $k$ is a finite field with $p^e$ elements and $k\to K$, the image of $k$ lies in the subfield for $d=er$, and `finiteConstantBaseHom` is the corresponding map $k\to\mathbb F_{p^{er}}$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite subfields of an algebraically closed field of characteristic p as fixed fields of Frobenius powers -/

noncomputable section
set_option autoImplicit false
open Polynomial
namespace WeilConjectures.CurveTrace.Twist
variable (K : Type*) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The subfield `{x | x ^ p ^ d = x}` of `K`. -/
def finiteConstantSubfield (d : ℕ) : Subfield K :=
  (iterateFrobenius K p d).eqLocusField (RingHom.id K)

theorem mem_finiteConstantSubfield (d : ℕ) (x : K) :
    x ∈ finiteConstantSubfield K p d ↔ x ^ p ^ d = x := by
  simp only [finiteConstantSubfield, RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply]

theorem finiteConstantSubfield_rootSet (d : ℕ) (hd : 0 < d) :
    (finiteConstantSubfield K p d : Set K) = (X ^ p ^ d - X : Polynomial K).rootSet K := by
  have hpow : 1 < p ^ d := Nat.one_lt_pow hd.ne' (Fact.out : p.Prime).one_lt
  ext x
  rw [SetLike.mem_coe, mem_finiteConstantSubfield, Polynomial.mem_rootSet_of_ne (FiniteField.X_pow_card_sub_X_ne_zero K hpow)]
  simp [sub_eq_zero]

theorem finiteConstantSubfield_finite (d : ℕ) (hd : 0 < d) : Finite (finiteConstantSubfield K p d) := by
  have h : (finiteConstantSubfield K p d : Set K).Finite := by
    rw [finiteConstantSubfield_rootSet K p d hd]
    exact Polynomial.rootSet_finite _ _
  exact h.to_subtype

theorem finiteConstantSubfield_card (d : ℕ) (hd : 0 < d) : Nat.card (finiteConstantSubfield K p d) = p ^ d := by
  have hpow : 1 < p ^ d := Nat.one_lt_pow hd.ne' (Fact.out : p.Prime).one_lt
  have hsep : (X ^ p ^ d - X : Polynomial K).Separable :=
    galois_poly_separable p _ (dvd_pow_self p hd.ne')
  have hc : Fintype.card ((X ^ p ^ d - X : Polynomial K).rootSet K) =
      (X ^ p ^ d - X : Polynomial K).natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain _)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq K hpow] at hc
  rw [← hc, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.setCongr (finiteConstantSubfield_rootSet K p d hd))

variable {k : Type*} [Field k] [Finite k] [Algebra k K] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e)

include he in
theorem base_mem_finiteConstantSubfield (r : ℕ) (x : k) :
    algebraMap k K x ∈ finiteConstantSubfield K p (e * r) := by
  rw [mem_finiteConstantSubfield, pow_mul, ← he, ← map_pow]
  letI : Fintype k := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card_pow]

/-- The map from a finite field with `p ^ e` elements to `{x | x ^ p ^ (e r) = x}`. -/
def finiteConstantBaseHom (r : ℕ) : k →+* finiteConstantSubfield K p (e * r) :=
  (algebraMap k K).codRestrict _ (base_mem_finiteConstantSubfield K p e he r)

theorem finiteConstantBaseHom_coe (r : ℕ) (x : k) :
    ((finiteConstantBaseHom K p e he r x : finiteConstantSubfield K p (e * r)) : K) = algebraMap k K x := rfl
end WeilConjectures.CurveTrace.Twist


