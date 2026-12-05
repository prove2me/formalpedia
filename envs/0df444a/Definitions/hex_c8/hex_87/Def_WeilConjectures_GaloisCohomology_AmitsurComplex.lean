-- Prove2me | Definitions.hex_c8.hex_87.Def_WeilConjectures_GaloisCohomology_AmitsurComplex
-- name    : WeilConjectures_GaloisCohomology_AmitsurComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:30.942424+00:00
-- url     : https://prove2.me/theorems/c8872e78-3278-589b-8292-1fa6178fec14
-- title:
--   The units of the Amitsur complex of a Galois extension as inhomogeneous cochains
-- statement:
--   Let $B/A$ be an extension of fields with Galois group $G=\operatorname{Gal}(B/A)$, and $R_n=\{\text{functions }G^n\to B\}$ (the ring `Rn A B n`), with the $A$-algebra maps $\iota_k:B\to R_n$, $\iota_k(b)(g)=g_0\cdots g_{k-1}(b)$.
--
--   - Face maps $\partial_i:R_n\to R_{n+1}$ (`face0`, `faceSucc`, `face`): $\partial_0f(g)=g_0\big(f(g_1,\dots,g_n)\big)$ and $\partial_{j+1}f(g)=f(g_0,\dots,g_jg_{j+1},\dots,g_n)$.
--   - `dU`: the alternating product $\prod_i(\partial_i)^{(-1)^i}$ on units, $R_n^\times\to R_{n+1}^\times$, written additively.
--   - `unitsCochainEquiv`: $R_n^\times$ is the group of inhomogeneous $n$-cochains of $G$ with values in $B^\times$, and under this identification `dU` is the inhomogeneous coboundary (`unitsCochainEquiv_dU`).
--   - `exists_d_eq_of_isZero`: if $H^{n+1}(G,M)=0$, every inhomogeneous $(n+1)$-cocycle is a coboundary.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. It is used for the vanishing of the Galois cohomology of the units of quasi-algebraically closed fields, J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Proposition 13.6 and its proof, p. 86–87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_4c.Def_WeilConjectures_GaloisCohomology_Amitsur
import Definitions.hex_7b.hex_a4.Def_WeilConjectures_GaloisCohomology_Vanishing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The units of the Amitsur complex of a Galois extension as inhomogeneous cochains -/

noncomputable section

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

lemma exists_d_eq_of_isZero {k G : Type} [CommRing k] [Group G] (A : Rep k G) (n : ℕ)
    (h : IsZero (groupCohomology A (n + 1))) (x : (Fin (n + 1) → G) → A)
    (hx : (inhomogeneousCochains.d A (n + 1)).hom x = 0) :
    ∃ y, (inhomogeneousCochains.d A n).hom y = x := by
  have hE : (groupCohomology.inhomogeneousCochains A).ExactAt (n + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hE
  obtain ⟨y, hy⟩ := hE x (by
    change ((groupCohomology.inhomogeneousCochains A).d (n + 1) (n + 2)).hom x = 0
    rw [groupCohomology.inhomogeneousCochains.d_def]
    exact hx)
  refine ⟨y, ?_⟩
  change ((groupCohomology.inhomogeneousCochains A).d n (n + 1)).hom y = x at hy
  rwa [groupCohomology.inhomogeneousCochains.d_def] at hy

variable (A B : Type) [Field A] [Field B] [Algebra A B]

/-- The face map `R n → R (n + 1)` sending `f` to `g ↦ g 0 (f (Fin.tail g))`. -/
def face0 (n : ℕ) : Rn A B n →ₐ[A] Rn A B (n + 1) where
  toFun f g := g 0 (f (Fin.tail g))
  map_one' := by ext; simp
  map_mul' f f' := by ext; simp
  map_zero' := by ext; simp
  map_add' f f' := by ext; simp
  commutes' a := by ext; simp

/-- The face map `R n → R (n + 1)` that multiplies the entries `j` and `j + 1` of the argument. -/
def faceSucc (n : ℕ) (j : Fin (n + 1)) : Rn A B n →ₐ[A] Rn A B (n + 1) where
  toFun f g := f (Fin.contractNth j (· * ·) g)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The `i`-th face map `R n → R (n + 1)`. -/
def face (n : ℕ) (i : Fin (n + 2)) : Rn A B n →ₐ[A] Rn A B (n + 1) :=
  Fin.cases (face0 A B n) (faceSucc A B n) i

@[simp] lemma face_zero (n : ℕ) : face A B n 0 = face0 A B n := rfl
@[simp] lemma face_succ (n : ℕ) (j : Fin (n + 1)) : face A B n j.succ = faceSucc A B n j := rfl

open Additive

/-- The alternating sum of the face maps on units, written additively. -/
def dU (n : ℕ) : Additive (Rn A B n)ˣ →+ Additive (Rn A B (n + 1))ˣ :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (Units.map (face A B n i : Rn A B n →* Rn A B (n + 1))).toAdditive

lemma dU_apply (n : ℕ) (c : Additive (Rn A B n)ˣ) :
    dU A B n c = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      ofMul (Units.map (face A B n i : Rn A B n →* Rn A B (n + 1)) (toMul c)) := by
  simp [dU]

/-- The units of `R n` as inhomogeneous `n`-cochains of the Galois group with values in the units of `B`. -/
def unitsCochainEquiv (n : ℕ) :
    Additive (Rn A B n)ˣ ≃+ ((Fin n → Gal(B/A)) → Rep.ofAlgebraAutOnUnits A B) :=
  (MulEquiv.piUnits).toAdditive

lemma unitsCochainEquiv_dU (n : ℕ) (c : Additive (Rn A B n)ˣ) :
    unitsCochainEquiv A B (n + 1) (dU A B n c) =
      (inhomogeneousCochains.d (Rep.ofAlgebraAutOnUnits A B) n).hom (unitsCochainEquiv A B n c) := by
  funext g
  have L0 : unitsCochainEquiv A B (n + 1)
      (ofMul (Units.map (face A B n 0 : Rn A B n →* Rn A B (n + 1)) (toMul c))) g =
      (Rep.ofAlgebraAutOnUnits A B).ρ (g 0) (unitsCochainEquiv A B n c (Fin.tail g)) := by
    apply toMul.injective
    apply Units.ext
    rfl
  have Ls : ∀ j : Fin (n + 1), unitsCochainEquiv A B (n + 1)
      (ofMul (Units.map (face A B n j.succ : Rn A B n →* Rn A B (n + 1)) (toMul c))) g =
      unitsCochainEquiv A B n c (Fin.contractNth j (· * ·) g) := fun j ↦ by
    apply toMul.injective
    apply Units.ext
    rfl
  rw [dU_apply, map_sum, Finset.sum_apply, Fin.sum_univ_succ, inhomogeneousCochains.d_hom_apply]
  congr 1
  · rw [map_zsmul, Pi.smul_apply, Fin.val_zero, pow_zero, one_smul, L0]
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, Pi.smul_apply, Ls, Fin.val_succ]
    rfl

end WeilConjectures.GaloisCohomology


