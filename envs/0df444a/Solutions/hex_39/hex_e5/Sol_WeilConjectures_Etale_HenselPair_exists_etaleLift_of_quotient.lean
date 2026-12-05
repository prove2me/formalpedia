-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.exists_etaleLift_of_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:49.75168+00:00
-- url     : https://prove2.me/submissions/8d5c26e2-0118-4f24-8778-1c6072b87d65

import Mathlib
import Definitions.hex_55.hex_91.Def_WeilConjectures_Etale_HenselFEtLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.exists_etaleLift_of_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u

variable {A : Type u} [CommRing A]

/-- An étale algebra over $A/I$ lifts to an étale algebra over $A$ -/
theorem _root_.solution
    (I : Ideal A) {B : Type u} [CommRing B] (f : A ⧸ I →+* B) (hf : f.Etale) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : C →+* B),
      Algebra.Etale A C ∧ Function.Surjective g ∧
        g.comp (algebraMap A C) = f.comp (Ideal.Quotient.mk I) ∧
        RingHom.ker g = I.map (algebraMap A C) := by
  let q : A →+* A ⧸ I := Ideal.Quotient.mk I
  let : Algebra (A ⧸ I) B := f.toAlgebra
  let : Algebra A B := (f.comp q).toAlgebra
  let : IsScalarTower A (A ⧸ I) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.Etale (A ⧸ I) B := hf.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 0 (A ⧸ I) B :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  obtain ⟨ι, σ, finσ, finι, P, hP⟩ := hstd.out
  let : P.HasCoeffs A := ⟨fun x _ ↦ Ideal.Quotient.mk_surjective x⟩
  let C₀ : Type u := P.ModelOfHasCoeffs A
  let preP₀ : Algebra.PreSubmersivePresentation A C₀ ι σ :=
    P.toPreSubmersivePresentation.ofHasCoeffs A
  let j : C₀ := preP₀.jacobian
  let C : Type u := Localization.Away j
  let locP : Algebra.PreSubmersivePresentation C₀ C Unit Unit :=
    Algebra.PreSubmersivePresentation.localizationAway C j
  let pre : Algebra.PreSubmersivePresentation A C (Unit ⊕ ι) (Unit ⊕ σ) :=
    locP.comp preP₀
  let full : Algebra.SubmersivePresentation A C (Unit ⊕ ι) (Unit ⊕ σ) :=
    { __ := pre
      jacobian_isUnit := by
        rw [show pre.jacobian = preP₀.jacobian • locP.jacobian from
          Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian locP preP₀]
        rw [Algebra.PreSubmersivePresentation.localizationAway_jacobian]
        rw [Algebra.smul_def preP₀.jacobian]
        change IsUnit (algebraMap C₀ C j * algebraMap C₀ C j)
        exact (IsLocalization.Away.algebraMap_isUnit (S := C) j).mul
          (IsLocalization.Away.algebraMap_isUnit (S := C) j) }
  have hdim : full.dimension = 0 := by
    rw [show full.dimension = locP.dimension + preP₀.dimension from
      Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension locP preP₀]
    have hloc : locP.dimension = 0 := by simp [Algebra.Presentation.dimension]
    have hbase : preP₀.dimension = 0 := by
      change Nat.card ι - Nat.card σ = 0
      simpa [Algebra.Presentation.dimension] using hP
    rw [hloc, hbase, add_zero]
  let : Algebra.IsStandardSmoothOfRelativeDimension 0 A C :=
    full.isStandardSmoothOfRelativeDimension hdim
  let : Algebra.Etale A C := inferInstance
  let E : (A ⧸ I) ⊗[A] C₀ ≃ₐ[A ⧸ I] B :=
    P.toPresentation.tensorModelOfHasCoeffsEquiv A
  let g₀ : C₀ →ₐ[A] B :=
    (E.toAlgHom.restrictScalars A).comp Algebra.TensorProduct.includeRight
  have hker₀ : RingHom.ker g₀.toRingHom = I.map (algebraMap A C₀) :=
    ker_tensorQuotientComparison' I E
  have hj₀ : j = Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs A) := by
    classical
    let : Fintype σ := Fintype.ofFinite σ
    change preP₀.jacobian = algebraMap (MvPolynomial ι A) C₀ preP₀.jacobiMatrix.det
    exact Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det preP₀
  have hj : g₀ j = P.jacobian := by
    rw [hj₀]
    change E (1 ⊗ₜ[A] Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs A)) = _
    rw [Algebra.Presentation.tensorModelOfHasCoeffsEquiv_tmul,
      Algebra.SubmersivePresentation.aeval_jacobianOfHasCoeffs]
    rw [map_one, one_mul]
  have hjunit : IsUnit (g₀ j) := hj ▸ P.jacobian_isUnit
  let g : C →ₐ[A] B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers j)
      (f := g₀) (fun y ↦
        (show Submonoid.powers j ≤ (IsUnit.submonoid B).comap g₀ from
          Submonoid.powers_le.mpr hjunit) y.property)
  have hg₀ : Function.Surjective g₀ :=
    E.surjective.comp (Algebra.TensorProduct.includeRight_surjective
      C₀ Ideal.Quotient.mk_surjective)
  have hg : Function.Surjective g := by
    intro b
    obtain ⟨c₀, rfl⟩ := hg₀ b
    refine ⟨algebraMap C₀ C c₀, ?_⟩
    exact IsLocalization.lift_eq _ _
  have hcompat : g.toRingHom.comp (algebraMap A C) =
      f.comp (Ideal.Quotient.mk I) := by
    ext a
    change g (algebraMap A C a) = f (Ideal.Quotient.mk I a)
    rw [g.commutes]
    rfl
  have hker : RingHom.ker g.toRingHom = I.map (algebraMap A C) :=
    ker_localizationLift' I j g₀ hjunit hker₀
  exact ⟨C, inferInstance, inferInstance, g.toRingHom, inferInstance, hg, hcompat, hker⟩

end WeilConjectures.Etale.HenselPair
end

end
