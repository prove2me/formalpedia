-- Prove2me | Definitions.hex_ac.hex_e3.Def_Algebra_SubmersivePresentation_LiftAcrossNilIdeal
-- name    : Algebra_SubmersivePresentation_LiftAcrossNilIdeal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:04.378155+00:00
-- url     : https://prove2.me/theorems/ace3cad7-ac74-509b-af38-394a38e9fbe9
-- title:
--   Lifting étale algebras across a nil ideal
-- statement:
--   Let $R$ be a commutative ring and $I\subseteq R$ an ideal all of whose elements are nilpotent.
--
--   - `Algebra.SubmersivePresentation.etaleModel_of_nilIdeal`: if an $R/I$-algebra $A$ has a square submersive presentation whose coefficients come from $R$, the $R$-algebra defined by the same equations over $R$ is étale (its Jacobian is a unit, being a unit modulo a nil ideal);
--   - `Algebra.Etale.liftAcrossNilIdeal`: for every étale $R/I$-algebra $A$, an étale $R$-algebra $C$ with an isomorphism $C/IC\cong A$ of $R/I$-algebras (lift the equations of a square presentation).
--
--   **Formalization Note.** The lemma that an element which is a unit modulo a nil ideal is a unit is `private` (`isUnitOfNilQuotient`).
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.2 (tag 039R), proof, p. 17. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.2 (tag 00U9), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_97.hex_d0.Def_Algebra_Etale_SquareSubmersivePresentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting étale algebras across a nil ideal -/

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace WeilConjectures.CommutativeAlgebra

private theorem isUnitOfNilQuotient
    {C : Type u} [CommRing C] (J : Ideal C)
    (hNil : ∀ x ∈ J, IsNilpotent x) (x : C)
    (hx : IsUnit (Ideal.Quotient.mk J x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (↑hx.unit⁻¹ : C ⧸ J)
  have hEq : Ideal.Quotient.mk J (x * y) = Ideal.Quotient.mk J 1 := by
    rw [map_mul, map_one, hy, IsUnit.mul_val_inv]
  have hMem : x * y - 1 ∈ J := Ideal.Quotient.eq.mp hEq
  have hProd : IsUnit (x * y) := by
    simpa only [sub_add_cancel] using (hNil (x * y - 1) hMem).isUnit_add_one
  refine IsUnit.of_mul_eq_one (y * ↑hProd.unit⁻¹) ?_
  rw [← mul_assoc, IsUnit.mul_val_inv]

end WeilConjectures.CommutativeAlgebra

theorem Algebra.SubmersivePresentation.etaleModel_of_nilIdeal
    (R : Type u) [CommRing R] (I : Ideal R)
    (hNil : ∀ x ∈ I, IsNilpotent x)
    {A : Type u} [CommRing A] [Algebra (R ⧸ I) A] [Algebra R A]
    [IsScalarTower R (R ⧸ I) A]
    {n : ℕ} (P : Algebra.SubmersivePresentation (R ⧸ I) A (Fin n) (Fin n))
    [P.HasCoeffs R] :
    Algebra.Etale R (P.ModelOfHasCoeffs R) := by
  classical
  let C : Type u := P.ModelOfHasCoeffs R
  let pre : Algebra.PreSubmersivePresentation R C (Fin n) (Fin n) :=
    P.toPreSubmersivePresentation.ofHasCoeffs R
  let j : C := pre.jacobian
  let J : Ideal C := I.map (algebraMap R C)
  let E : (R ⧸ I) ⊗[R] C ≃ₐ[R ⧸ I] A :=
    P.toPresentation.tensorModelOfHasCoeffsEquiv R
  let e : (C ⧸ J) ≃ₐ[R ⧸ I] A :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).trans E
  have hJacobianRepresentative :
      j = Ideal.Quotient.mk _ (P.jacobianOfHasCoeffs R) := by
    letI decidableRelations : DecidableEq (Fin n) := Classical.decEq (Fin n)
    letI relationEnumeration : Fintype (Fin n) := Fintype.ofFinite (Fin n)
    change pre.jacobian = algebraMap (MvPolynomial (Fin n) R) C pre.jacobiMatrix.det
    exact pre.jacobian_eq_jacobiMatrix_det
  have hJacobianImage : e (Ideal.Quotient.mk J j) = P.jacobian := by
    change E ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I)
      (Ideal.Quotient.mk J j)) = P.jacobian
    rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
      hJacobianRepresentative, Algebra.Presentation.tensorModelOfHasCoeffsEquiv_tmul,
      Algebra.SubmersivePresentation.aeval_jacobianOfHasCoeffs, map_one, one_mul]
  have hUnitImage : IsUnit (e (Ideal.Quotient.mk J j)) := by
    rw [hJacobianImage]
    exact P.jacobian_isUnit
  have hUnitQuotient : IsUnit (Ideal.Quotient.mk J j) :=
    (isUnit_map_iff e (Ideal.Quotient.mk J j)).mp hUnitImage
  have hImageNil : J ≤ nilradical C := by
    apply (Ideal.map_le_iff_le_comap).mpr
    intro x hx
    exact mem_nilradical.mpr ((hNil x hx).map (algebraMap R C))
  have hNilJ : ∀ z ∈ J, IsNilpotent z :=
    fun z hz => mem_nilradical.mp (hImageNil hz)
  have hUnit : IsUnit j :=
    WeilConjectures.CommutativeAlgebra.isUnitOfNilQuotient J hNilJ j hUnitQuotient
  let full : Algebra.SubmersivePresentation R C (Fin n) (Fin n) := {
    __ := pre
    jacobian_isUnit := hUnit }
  have hDimension : full.dimension = 0 := by
    change Nat.card (Fin n) - Nat.card (Fin n) = 0
    exact Nat.sub_self _
  exact Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr
    (full.isStandardSmoothOfRelativeDimension hDimension)

/-- An étale `R`-algebra whose reduction modulo the nil ideal `I` is isomorphic to the given étale `R ⧸ I`-algebra. -/
def Algebra.Etale.liftAcrossNilIdeal
    (R : Type u) [CommRing R] (I : Ideal R)
    (hNil : ∀ x ∈ I, IsNilpotent x)
    (A : Type u) [CommRing A] [Algebra (R ⧸ I) A] [Algebra.Etale (R ⧸ I) A] :
    Σ C : CommAlgCat.{u} R,
      {e : (C ⧸ I.map (algebraMap R C)) ≃ₐ[R ⧸ I] A // Algebra.Etale R C} := by
  letI composedAlgebra : Algebra R A :=
    ((algebraMap (R ⧸ I) A).comp (Ideal.Quotient.mk I)).toAlgebra
  letI scalarTower : IsScalarTower R (R ⧸ I) A :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨n, P, hMap⟩ := Algebra.Etale.squareSubmersivePresentation (R ⧸ I) A
  letI coefficientLifts : P.HasCoeffs R :=
    ⟨fun x _ => Ideal.Quotient.mk_surjective x⟩
  let C : Type u := P.ModelOfHasCoeffs R
  have hEtale : Algebra.Etale R C :=
    Algebra.SubmersivePresentation.etaleModel_of_nilIdeal R I hNil P
  let E : (R ⧸ I) ⊗[R] C ≃ₐ[R ⧸ I] A :=
    P.toPresentation.tensorModelOfHasCoeffsEquiv R
  exact ⟨CommAlgCat.of R C,
    ⟨(Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).trans E, hEtale⟩⟩


