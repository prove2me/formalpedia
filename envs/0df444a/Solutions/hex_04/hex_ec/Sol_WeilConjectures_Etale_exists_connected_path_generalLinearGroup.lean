-- Prove2me | solution 1 for WeilConjectures.Etale.exists_connected_path_generalLinearGroup
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:08.157218+00:00
-- url     : https://prove2.me/submissions/5e9a0b95-2b25-4c07-a6d5-270b8a0af29a

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_connected_path_generalLinearGroup`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Any invertible matrix is joined to the identity over a connected base -/
theorem _root_.solution (K : Type) [Field K] (d : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin d) K) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B), Algebra.FiniteType K B ∧
      ConnectedSpace (Spec (.of B)) ∧ ∃ (M : Matrix.GeneralLinearGroup (Fin d) B) (φ₀ φ₁ : B →ₐ[K] K),
        Matrix.GeneralLinearGroup.map φ₀.toRingHom M = 1 ∧
          Matrix.GeneralLinearGroup.map φ₁.toRingHom M = g := by
  classical

  let Ml : Matrix (Fin d) (Fin d) (Polynomial K) :=
    Matrix.of fun i j ↦ (1 - Polynomial.X) * (1 : Matrix (Fin d) (Fin d) (Polynomial K)) i j +
      Polynomial.X * Polynomial.C ((g : Matrix (Fin d) (Fin d) K) i j)
  let f : Polynomial K := Ml.det
  have hev (t : K) : (Polynomial.evalRingHom t).mapMatrix Ml =
      Matrix.of fun i j ↦ (1 - t) * (1 : Matrix (Fin d) (Fin d) K) i j + t * (g : Matrix (Fin d) (Fin d) K) i j := by
    ext i j
    by_cases h : i = j <;> simp [Ml, Matrix.one_apply, h] <;> ring
  have hf (t : K) : Polynomial.eval t f =
      (Matrix.of fun i j ↦ (1 - t) * (1 : Matrix (Fin d) (Fin d) K) i j +
        t * (g : Matrix (Fin d) (Fin d) K) i j).det := by
    rw [← hev t, ← RingHom.map_det]
    rfl
  have h0 : Matrix.of (fun i j ↦ (1 - (0 : K)) * (1 : Matrix (Fin d) (Fin d) K) i j +
      0 * (g : Matrix (Fin d) (Fin d) K) i j) = 1 := by
    ext i j; simp
  have h1 : Matrix.of (fun i j ↦ (1 - (1 : K)) * (1 : Matrix (Fin d) (Fin d) K) i j +
      1 * (g : Matrix (Fin d) (Fin d) K) i j) = (g : Matrix (Fin d) (Fin d) K) := by
    ext i j; simp
  have hu0 : IsUnit (Polynomial.eval 0 f) := by rw [hf, h0, Matrix.det_one]; exact isUnit_one
  have hu1 : IsUnit (Polynomial.eval 1 f) := by
    rw [hf, h1]; exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hu0
  let B := Localization.Away f
  have : IsDomain B := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have : Algebra.FinitePresentation (Polynomial K) B := IsLocalization.Away.finitePresentation f
  have hB : Algebra.FiniteType K B := Algebra.FiniteType.trans (S := Polynomial K) inferInstance inferInstance

  have hdet : IsUnit ((algebraMap (Polynomial K) B).mapMatrix Ml).det := by
    rw [← RingHom.map_det]; exact IsLocalization.Away.algebraMap_isUnit f
  let M : Matrix.GeneralLinearGroup (Fin d) B := ((Matrix.isUnit_iff_isUnit_det _).mpr hdet).unit

  have hpt (t : K) (ht : IsUnit (Polynomial.eval t f)) :
      ∀ y : Submonoid.powers f, IsUnit (Polynomial.aeval t (y : Polynomial K)) := by
    rintro ⟨y, n, rfl⟩
    simpa [Polynomial.aeval_def] using ht.pow n
  let φ (t : K) (ht : IsUnit (Polynomial.eval t f)) : B →ₐ[K] K :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := Polynomial.aeval t) (hpt t ht)
  have hφ (t : K) (ht : IsUnit (Polynomial.eval t f)) :
      Matrix.GeneralLinearGroup.map (φ t ht).toRingHom M =
        Matrix.of fun i j ↦ (1 - t) * (1 : Matrix (Fin d) (Fin d) K) i j +
          t * (g : Matrix (Fin d) (Fin d) K) i j := by
    rw [← hev t]
    ext i j
    change (φ t ht) (algebraMap (Polynomial K) B (Ml i j)) = Polynomial.eval t (Ml i j)
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    exact congrFun (Polynomial.coe_aeval_eq_eval t) (Ml i j)
  refine ⟨B, inferInstance, inferInstance, hB, inferInstance, M, φ 0 hu0, φ 1 hu1, ?_, ?_⟩
  · apply Units.ext; rw [hφ 0 hu0, h0]; rfl
  · apply Units.ext; rw [hφ 1 hu1, h1]

end WeilConjectures.Etale
end

end
