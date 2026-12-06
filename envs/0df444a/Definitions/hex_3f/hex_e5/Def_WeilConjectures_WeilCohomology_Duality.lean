-- Prove2me | Definitions.hex_3f.hex_e5.Def_WeilConjectures_WeilCohomology_Duality
-- name    : WeilConjectures_WeilCohomology_Duality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:57.486699+00:00
-- url     : https://prove2.me/theorems/3fe5d6c8-398e-5298-9cd6-f70e66c51ff7
-- title:
--   Perfect pairings, similitudes and characteristic polynomials
-- statement:
--   Let $p:M\times N\to R$ be a perfect pairing and $f,g$ endomorphisms with $p(fx,gy)=c\,p(x,y)$, $c\neq0$. Then $f$ is invertible, $g$ is $c$ times the transpose of $f^{-1}$ under $p$ (`smul_symm_apply_eq_of_pairing_similitude`), so the characteristic polynomial of $g$ is determined by that of $f$; and the dual endomorphism has the same characteristic polynomial (`charpoly_dualMap`).
-- source:
--   Standard linear algebra (e.g. Bourbaki, Algèbre, IX); used as in Deligne, Weil I, §1; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Definitions.hex_73.hex_c3.Def_FiniteFields_LinearAlgebra_Fredholm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Perfect pairings, similitudes and characteristic polynomials -/

open Polynomial

noncomputable section

namespace WeilConjectures.WeilCohomology

universe u v w

section Ported

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

theorem conj_toPerfPair_apply_apply (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair]
    (f : Module.End R M) (g : Module.End R N)
    (h : ∀ x y, p (f x) y = p x (g y)) (l : Module.Dual R N) (y : N) :
    p.toPerfPair.conj f l y = l (g y) := by
  change p (f (p.toPerfPair.symm l)) y = l (g y)
  rw [h]
  exact congrArg (fun a : Module.Dual R N => a (g y)) (p.apply_symm_toPerfPair_self l)

theorem conj_toPerfPair_eq_dualMap (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair]
    (f : Module.End R M) (g : Module.End R N)
    (h : ∀ x y, p (f x) y = p x (g y)) :
    p.toPerfPair.conj f = g.dualMap := by
  ext l y
  exact conj_toPerfPair_apply_apply p f g h l y

theorem smul_symm_apply_eq_of_pairing_similitude (p : M →ₗ[R] N →ₗ[R] R)
    (f : M ≃ₗ[R] M) (g : Module.End R N) (c : R)
    (h : ∀ x y, p (f x) (g y) = c * p x y) (x : M) (y : N) :
    p ((c • f.symm.toLinearMap) x) y = p x (g y) := by
  calc
    p ((c • f.symm.toLinearMap) x) y = c * p (f.symm x) y := by simp
    _ = p x (g y) := by simpa using (h (f.symm x) y).symm

variable [Module.Free R M] [Module.Finite R M]

theorem charpoly_dualMap (f : Module.End R M) : f.dualMap.charpoly = f.charpoly := by
  let b := Module.Free.chooseBasis R M
  rw [← LinearMap.charpoly_toMatrix f b,
    ← LinearMap.charpoly_toMatrix f.dualMap b.dualBasis]
  simp [LinearMap.dualMap_def, LinearMap.toMatrix_transpose]

variable [Module.Free R N] [Module.Finite R N]

theorem charpoly_eq_of_isPerfPair (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair]
    (f : Module.End R M) (g : Module.End R N)
    (h : ∀ x y, p (f x) y = p x (g y)) : f.charpoly = g.charpoly := by
  rw [← p.toPerfPair.charpoly_conj f, conj_toPerfPair_eq_dualMap p f g h, charpoly_dualMap]

theorem charpoly_eq_smul_symm_of_isPerfPair (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair]
    (f : M ≃ₗ[R] M) (g : Module.End R N) (c : R)
    (h : ∀ x y, p (f x) (g y) = c * p x y) :
    g.charpoly = (c • f.symm.toLinearMap).charpoly := by
  symm
  apply charpoly_eq_of_isPerfPair p (c • f.symm.toLinearMap) g
  intro x y
  exact smul_symm_apply_eq_of_pairing_similitude p f g c h x y

end Ported

section Field

variable {K : Type u} [Field K]
variable {M : Type v} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable {N : Type w} [AddCommGroup N] [Module K N] [FiniteDimensional K N]

omit [FiniteDimensional K M] [FiniteDimensional K N] in

theorem injective_of_similitude (p : M →ₗ[K] N →ₗ[K] K) [p.IsPerfPair]
    (f : Module.End K M) (g : Module.End K N) {c : K} (hc : c ≠ 0)
    (h : ∀ x y, p (f x) (g y) = c * p x y) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hp : p x = 0 := by
    ext y
    have := h x y
    rw [hx, map_zero, LinearMap.zero_apply] at this
    simpa [hc] using this.symm
  exact p.toPerfPair.injective (by simpa [LinearMap.toPerfPair_apply] using hp)

theorem charpolyRev_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (c : K) :
    (c • A).charpolyRev = A.charpolyRev.comp (C c * X) := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_compRingHom_apply,
    RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Polynomial.coe_compRingHom_apply]
  split_ifs <;> simp only [sub_comp, one_comp, zero_comp, mul_comp, X_comp, C_comp, C_mul] <;> ring

theorem fredholmDeterminant_eq_of_similitude (p : M →ₗ[K] N →ₗ[K] K) [p.IsPerfPair]
    (f : Module.End K M) (g : Module.End K N) {c : K} (hc : c ≠ 0)
    (h : ∀ x y, p (f x) (g y) = c * p x y) :
    ∃ κ : K, κ ≠ 0 ∧ FiniteFields.LinearAlgebra.fredholmDeterminant g =
      C κ * (FiniteFields.LinearAlgebra.fredholmDeterminant f).reverse.comp (C c * X) := by
  have hinj := injective_of_similitude p f g hc h
  let e : M ≃ₗ[K] M := LinearEquiv.ofInjectiveEndo f hinj
  have he : (e : Module.End K M) = f := rfl
  have hchar := charpoly_eq_smul_symm_of_isPerfPair p e g c h
  let b := Module.Free.chooseBasis K M
  let A := LinearMap.toMatrix b b f
  have hf : IsUnit f := (LinearMap.isUnit_iff_ker_eq_bot f).mpr (LinearMap.ker_eq_bot.mpr hinj)
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    show IsUnit (LinearMap.toMatrix b b f).det
    rw [LinearMap.det_toMatrix]
    exact LinearMap.isUnit_det f hf
  have hinv : LinearMap.toMatrix b b (e.symm : Module.End K M) = A⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_one b]
    congr 1
    ext x
    show e.symm (e x) = x
    exact e.symm_apply_apply x
  have hdet : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).mp hA |>.ne_zero
  refine ⟨(-1) ^ Fintype.card (Module.Free.ChooseBasisIndex K M) * A.det⁻¹, ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (inv_ne_zero hdet)
  · have hfd : FiniteFields.LinearAlgebra.fredholmDeterminant f = A.charpolyRev := by
      rw [FiniteFields.LinearAlgebra.fredholmDeterminant, ← LinearMap.charpoly_toMatrix f b,
        Matrix.reverse_charpoly]
    have hsign : ((-1 : K[X]) ^ Fintype.card (Module.Free.ChooseBasisIndex K M)) =
        C ((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex K M)) := by simp
    rw [FiniteFields.LinearAlgebra.fredholmDeterminant, hchar, ← LinearMap.charpoly_toMatrix _ b,
      map_smul, hinv, Matrix.reverse_charpoly, charpolyRev_smul, ← Matrix.reverse_charpoly,
      Matrix.charpoly_inv A hA, hfd, hsign, reverse_mul_of_domain, reverse_mul_of_domain,
      reverse_C, reverse_C, mul_comp, mul_comp, C_comp, C_comp, ← C_mul,
      Ring.inverse_eq_inv']

end Field

end WeilConjectures.WeilCohomology


