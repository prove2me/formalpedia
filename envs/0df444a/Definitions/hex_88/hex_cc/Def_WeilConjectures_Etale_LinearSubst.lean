-- Prove2me | Definitions.hex_88.hex_cc.Def_WeilConjectures_Etale_LinearSubst
-- name    : WeilConjectures_Etale_LinearSubst
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:35.861151+00:00
-- url     : https://prove2.me/theorems/88cc10f3-f6f7-58e6-a3f2-bd7afefb4a15
-- title:
--   Linear substitutions of polynomial rings and the induced automorphisms of affine space
-- statement:
--   For a commutative ring $R$, $d$ and a matrix $M$, `linearSubst R d M` is the $R$-algebra endomorphism of $R[x_1,\dots,x_d]$ sending $x_i\mapsto\sum_jM_{ij}x_j$. It satisfies $\sigma_M\circ\sigma_N=\sigma_{NM}$ and $\sigma_1=\mathrm{id}$, so for $M\in GL_d(R)$ the maps $\sigma_M$, $\sigma_{M^{-1}}$ are inverse; `linearSubstIso R d M` is the induced automorphism $\operatorname{Spec}(\sigma_M)$ of $\mathbb A^d_R$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.8 and 2.8.2, p. 357; Elementary commutative algebra; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Linear substitutions of polynomial rings and the induced automorphisms of affine space -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- The `R`-algebra map `X i ↦ ∑ j, M i j * X j` of the polynomial ring in `d` variables. -/
def linearSubst (R : Type) [CommRing R] (d : ℕ) (M : Matrix (Fin d) (Fin d) R) :
    MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R :=
  MvPolynomial.aeval fun i ↦ ∑ j : Fin d, MvPolynomial.C (M i j) * MvPolynomial.X j

/-- `σ_M ∘ σ_N = σ_{N M}`. -/
theorem linearSubst_comp (R : Type) [CommRing R] (d : ℕ) (M N : Matrix (Fin d) (Fin d) R) :
    (linearSubst R d M).comp (linearSubst R d N) = linearSubst R d (N * M) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [linearSubst, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- `σ_1` is the identity. -/
theorem linearSubst_one (R : Type) [CommRing R] (d : ℕ) :
    linearSubst R d 1 = AlgHom.id R (MvPolynomial (Fin d) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [linearSubst, Matrix.one_apply]

/-- `σ_M (σ_{M⁻¹} x) = x` for `M` invertible. -/
theorem linearSubst_apply_inv (R : Type) [CommRing R] (d : ℕ) (M : Matrix.GeneralLinearGroup (Fin d) R)
    (x : MvPolynomial (Fin d) R) :
    linearSubst R d (M : Matrix (Fin d) (Fin d) R) (linearSubst R d (↑M⁻¹ : Matrix (Fin d) (Fin d) R) x) = x := by
  have h := DFunLike.congr_fun (linearSubst_comp R d (M : Matrix (Fin d) (Fin d) R) ↑M⁻¹) x
  rw [AlgHom.comp_apply] at h
  rw [h, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one,
    linearSubst_one]
  rfl

/-- `σ_{M⁻¹} (σ_M x) = x` for `M` invertible. -/
theorem linearSubst_inv_apply (R : Type) [CommRing R] (d : ℕ) (M : Matrix.GeneralLinearGroup (Fin d) R)
    (x : MvPolynomial (Fin d) R) :
    linearSubst R d (↑M⁻¹ : Matrix (Fin d) (Fin d) R) (linearSubst R d (M : Matrix (Fin d) (Fin d) R) x) = x := by
  have h := DFunLike.congr_fun (linearSubst_comp R d (↑M⁻¹ : Matrix (Fin d) (Fin d) R) ↑M) x
  rw [AlgHom.comp_apply] at h
  rw [h, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one,
    linearSubst_one]
  rfl

/-- The automorphism `Spec σ_M` of affine `d`-space over `R`, for `M` invertible. -/
def linearSubstIso (R : Type) [CommRing R] (d : ℕ) (M : Matrix.GeneralLinearGroup (Fin d) R) :
    Spec (.of (MvPolynomial (Fin d) R)) ≅ Spec (.of (MvPolynomial (Fin d) R)) where
  hom := Spec.map (CommRingCat.ofHom (linearSubst R d (M : Matrix (Fin d) (Fin d) R)).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (linearSubst R d (↑M⁻¹ : Matrix (Fin d) (Fin d) R)).toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    convert Spec.map_id (CommRingCat.of (MvPolynomial (Fin d) R)) using 2
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ linearSubst_apply_inv R d M x)
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    convert Spec.map_id (CommRingCat.of (MvPolynomial (Fin d) R)) using 2
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ linearSubst_inv_apply R d M x)

end WeilConjectures.Etale


