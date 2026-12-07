-- Prove2me | Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair
-- name    : WeilConjectures_Etale_HenselizationPair
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:49.150677+00:00
-- url     : https://prove2.me/theorems/258c41b9-e7a5-557e-b0d8-fdcbd103deb6
-- title:
--   The algebraic henselization of a pair (A, I): counit, quotient, and a criterion for henselian pairs
-- statement:
--   Let $A$ be a ring, $I$ an ideal and $H$ the algebraic henselization of $A\to A/I$ (`pairHenselization`, from `FiniteFields_Etale_AlgebraicHenselization`).
--   - `algebraicHenselizationCounit f`: the ring map from the algebraic henselization of $f:A\to C$ to $C$, restricting to $f$ on $A$; for $f:A\to A/I$ (`henselizationQuotientMap`) it is surjective with kernel $IH$, so that `quotientEquiv` identifies $H/IH$ with $A/I$, and $A/I\to H/IH$ is bijective.
--   - Criterion (`henselian_if_exists_section`): if $I$ lies in the Jacobson radical of $R$ and every étale $R$-algebra $S$ with an $R$-algebra map $S\to R/I$ has a section lifting it, then $(R,I)$ is henselian. The proof uses the standard étale algebra $R[x,y]/(f(x),f'(x)y-1)$ (private construction, with its submersive presentation).
-- source:
--   Stacks Project, Tag 0A02 (the henselization of a pair is henselian), as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The algebraic henselization of a pair (A, I): counit, quotient, and a criterion for henselian pairs -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale

open private henselizationToTarget coreHenselizationHomEquivAtAlgebraMap
  QuotientImplementation.algebraicHenselizationCounit_surjective
  QuotientImplementation.algebraicHenselizationCounit_ker
  from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

variable {A C : Type u} [CommRing A] [CommRing C]

/-- The ring map from the algebraic henselization of `f : A →+* C` to `C`. -/
noncomputable def algebraicHenselizationCounit (f : A →+* C) :
    algebraicHenselization f →+* C :=
  henselizationToTarget f

theorem algebraicHenselizationCounit_comp_algebraMap (f : A →+* C) :
    (algebraicHenselizationCounit f).comp (algebraMap A (algebraicHenselization f)) = f := by
  letI := f.toAlgebra
  exact RingHom.ext fun a ↦ (algebraicHenselizationToTarget f).hom.commutes a

theorem algebraicHenselizationCounit_quotient_surjective (I : Ideal A) :
    Function.Surjective
      (algebraicHenselizationCounit ((RingHom.id (A ⧸ I)).comp (Ideal.Quotient.mk I))) :=
  QuotientImplementation.algebraicHenselizationCounit_surjective I (RingHom.id _)
    (RingHom.isIndEtale_id _)

theorem algebraicHenselizationCounit_quotient_ker (I : Ideal A) :
    RingHom.ker
        (algebraicHenselizationCounit ((RingHom.id (A ⧸ I)).comp (Ideal.Quotient.mk I))) =
      I.map (algebraMap A
        (algebraicHenselization ((RingHom.id (A ⧸ I)).comp (Ideal.Quotient.mk I)))) :=
  QuotientImplementation.algebraicHenselizationCounit_ker I (RingHom.id _)
    (RingHom.isIndEtale_id _)

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

universe u

section Criterion

open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

private def idealJ (f : R[X]) : Ideal (MvPolynomial (Fin 2) R) :=
  (span (Set.range
    ![toMvPolynomial (0 : Fin 2) f, (toMvPolynomial (0 : Fin 2) f.derivative) * X 1 - 1]))

private def S : Type u := MvPolynomial (Fin 2) R ⧸ (idealJ f)

private instance commRing_S : CommRing (S f) := by
  unfold S
  infer_instance

private instance algebra_S : Algebra R (S f) := by
  unfold S
  infer_instance

private def presentationS : Presentation R (S f) (Fin 2) (Fin 2) := by
  let s : (S f) → (MvPolynomial (Fin 2) R) :=
    Function.surjInv (f := (Ideal.Quotient.mk (idealJ f))) Quotient.mk_surjective
  have hs (x : S f) : Ideal.Quotient.mk _ (s x) = x := by
    rw [Function.surjInv_eq (f := (Ideal.Quotient.mk (idealJ f)))]
  apply Presentation.naive s hs

private def preSubmersivePresentationS : PreSubmersivePresentation R (S f) (Fin 2) (Fin 2) := {
  toPresentation := presentationS f
  map := id
  map_inj _ _ h := h
}

@[simp]
theorem pderiv_toMvPolynomial_eq_zero_of_ne (n : ℕ) (i j : Fin n) (h : i ≠ j) :
    (pderiv i) ((toMvPolynomial j) f) = 0 := by
  induction f using Polynomial.induction_on with
  | C a => simp
  | add p q _ _ => simp_all
  | monomial n a _ => simp [Pi.single_eq_of_ne h.symm]

@[simp]
theorem pderiv_toMvPolynomial_eq_toMvPolynomial_pderiv (n : ℕ) (i : Fin n) :
    (pderiv i) ((toMvPolynomial i) f) = (toMvPolynomial i) f.derivative := by
  induction f using Polynomial.induction_on with
  | C a => simp
  | add p q _ _ => simp_all
  | monomial n a _ => simp

private lemma preSubmersivePresentationS_jacobiMatrix_00 :
    (preSubmersivePresentationS f).jacobiMatrix 0 0 =
    (mk (idealJ f) (toMvPolynomial (0 : Fin 2) f.derivative)) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp [preSubmersivePresentationS, presentationS]

private lemma preSubmersivePresentationS_jacobiMatrix_11 :
    (preSubmersivePresentationS f).jacobiMatrix 1 1 =
    (mk (idealJ f) (toMvPolynomial (0 : Fin 2) f.derivative)) := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp [preSubmersivePresentationS, presentationS]

private lemma preSubmersivePresentationS_jacobiMatrix_01 :
    (preSubmersivePresentationS f).jacobiMatrix 1 0 = 0 := by
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp [preSubmersivePresentationS, presentationS]

private def submersivePresentationS (f : R[X]) :
    SubmersivePresentation R (S f) (Fin 2) (Fin 2) := {
  toPreSubmersivePresentation := preSubmersivePresentationS f
  jacobian_isUnit := by
    let f' := (mk (idealJ f) (toMvPolynomial (0 : Fin 2) f.derivative))
    have unit_f' : IsUnit f' := by
      apply IsUnit.of_mul_eq_one (mk (idealJ f) (X 1))
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), mk_eq_mk_iff_sub_mem]
      apply Ideal.subset_span
      simp
    have : (preSubmersivePresentationS f).jacobian = f' * f' := by
      rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
      rw [Matrix.det_fin_two]
      have (x : (MvPolynomial (Fin 2) R)) :
          (algebraMap (preSubmersivePresentationS f).Ring (S f)) x = mk (idealJ f) x := by rfl
      rw [this]
      simp only [Fin.isValue, map_sub, map_mul]
      rw [preSubmersivePresentationS_jacobiMatrix_00]
      rw [preSubmersivePresentationS_jacobiMatrix_11]
      rw [preSubmersivePresentationS_jacobiMatrix_01]
      simp [f']
    rw [this]
    simp [unit_f']
}

private instance isStandardSmoothOfRelativeDimension_S : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

private theorem aeval_zero_of_mem_span {I : Ideal R} {f : R[X]} {a₀ : R}
    (e : Polynomial.eval a₀ f ∈ I)
    (u : IsUnit ((mk I) ((derivative f).eval a₀))) {a : MvPolynomial (Fin 2) R}
    (ha : a ∈ idealJ f) :
    (MvPolynomial.aeval
    ![(mk I) a₀, u.unit.inv]) a = 0 := by
  suffices hJ : idealJ f ≤ RingHom.ker (MvPolynomial.aeval ![(mk I) a₀, u.unit.inv]) by
    exact hJ ha
  simp only [idealJ, Nat.succ_eq_add_one, Nat.reduceAdd, span_le]
  intro a ha
  simp only [Fin.isValue, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  symm at ha
  cases ha with
  | inl ha =>
    rw [ha]
    simp only [SetLike.mem_coe, RingHom.mem_ker, aeval_toMvPolynomial,
      Matrix.cons_val_zero]
    rw [← Ideal.Quotient.algebraMap_eq, Polynomial.aeval_algebraMap_apply,
      Ideal.Quotient.algebraMap_eq]
    simp [Ideal.Quotient.eq_zero_iff_mem, e]
  | inr ha =>
    rw [ha]
    simp only [Fin.isValue, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      map_mul, aeval_toMvPolynomial, Matrix.cons_val_zero, MvPolynomial.aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one]
    conv =>
      enter [1, 1, 1]
      rw [← Ideal.Quotient.algebraMap_eq, Polynomial.aeval_algebraMap_apply,
        Ideal.Quotient.algebraMap_eq]
    simp

private def g {I : Ideal R} {f : R[X]} {a₀ : R} (e : Polynomial.eval a₀ f ∈ I)
    (u : IsUnit ((Ideal.Quotient.mk I) (Polynomial.eval a₀ (derivative f)))) :
    S f →ₐ[R] R ⧸ I :=
  Ideal.Quotient.liftₐ (idealJ f)
    (MvPolynomial.aeval ![(mk I) a₀, u.unit.inv])
    (fun _ ↦ aeval_zero_of_mem_span e u)

theorem henselian_if_exists_section (R : Type u)
    [CommRing R] (I : Ideal R) (hI : I ≤ Ring.jacobson R)
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.Etale R S] (g : S →ₐ[R] R ⧸ I),
    ∃ σ : S →ₐ[R] R, (Ideal.Quotient.mk I).comp (σ : S →+* R) = g) :
    HenselianRing R I where
  jac := Ideal.jacobson_bot (R := R) ▸ hI
  is_henselian := by
    intro f monic a₀ e u
    obtain ⟨σ, hσ⟩ := h (S f) (g e u)
    use σ (mk _ (X 0))
    constructor
    · rw [IsRoot]
      suffices hs : Polynomial.aeval (mk (idealJ f) (X 0)) f = 0 by
        calc
          _ = aeval (σ ((Ideal.Quotient.mk (idealJ f)) (MvPolynomial.X 0))) f := rfl
          _ = σ (aeval ((Ideal.Quotient.mk (idealJ f)) (MvPolynomial.X 0)) f) :=
                Polynomial.aeval_algHom_apply _ _ _
          _ = 0 := by rw [hs]; simp
      suffices ht : Ideal.Quotient.mk (idealJ f) (Polynomial.aeval (X 0) f) = 0 by
        rw [← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply,
          Ideal.Quotient.mkₐ_eq_mk R, ht]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simp only [idealJ, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.range_cons,
        Matrix.range_empty, Set.union_empty, Set.union_singleton]
      suffices this : (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))) f = (toMvPolynomial 0) f by
        rw [this]
        apply Ideal.subset_span
        simp
      rfl
    · suffices hq : (Ideal.Quotient.mk I) (σ ((Ideal.Quotient.mk (idealJ f)) (X 0)) - a₀) = 0 by
        apply Ideal.Quotient.eq_zero_iff_mem.mp hq
      calc
        _ = (Ideal.Quotient.mk I) (σ ((Ideal.Quotient.mk (idealJ f)) (X 0)))
              - (Ideal.Quotient.mk I) a₀ := by simp
        _ = ((Ideal.Quotient.mk I).comp σ.toRingHom) ((Ideal.Quotient.mk (idealJ f)) (X 0))
              - (Ideal.Quotient.mk I) a₀ := by simp
        _ = (g e u).toRingHom ((Ideal.Quotient.mk (idealJ f)) (X 0))
              - (Ideal.Quotient.mk I) a₀ := by simp [hσ]
        _ = 0 := by
          rw [sub_eq_zero, g]
          exact (Ideal.Quotient.lift_mk _ _ _).trans (by simp)

end Criterion

section AlgebraicHenselization

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The quotient map `A → A ⧸ I`, in the form used for the henselization of the pair. -/
noncomputable abbrev henselizationQuotientMap : A →+* A ⧸ I :=
  (RingHom.id (A ⧸ I)).comp (Ideal.Quotient.mk I)

/-- The algebraic henselization of the pair `(A, I)`. -/
noncomputable abbrev pairHenselization : CommAlgCat.{u} A :=
  algebraicHenselization (henselizationQuotientMap I)

/-- `H ⧸ I H ≃+* A ⧸ I` for the henselization `H` of the pair. -/
noncomputable def quotientEquiv :
    pairHenselization I ⧸ I.map (algebraMap A (pairHenselization I)) ≃+* A ⧸ I :=
  (Ideal.quotEquivOfEq (algebraicHenselizationCounit_quotient_ker I).symm).trans
    (RingHom.quotientKerEquivOfSurjective (algebraicHenselizationCounit_quotient_surjective I))

theorem quotientEquiv_mk_algebraMap (a : A) :
    quotientEquiv I (Ideal.Quotient.mk _ (algebraMap A (pairHenselization I) a)) =
      Ideal.Quotient.mk I a :=
  RingHom.congr_fun (algebraicHenselizationCounit_comp_algebraMap (henselizationQuotientMap I)) a

theorem quotientMap_bijective :
    Function.Bijective (Ideal.quotientMap (I.map (algebraMap A (pairHenselization I)))
      (algebraMap A (pairHenselization I)) Ideal.le_comap_map) := by
  have h : (quotientEquiv I : _ →+* A ⧸ I).comp (Ideal.quotientMap _
      (algebraMap A (pairHenselization I)) Ideal.le_comap_map) = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
    simpa using quotientEquiv_mk_algebraMap I a
  have hinj : Function.Injective (Ideal.quotientMap (I.map (algebraMap A (pairHenselization I)))
      (algebraMap A (pairHenselization I)) Ideal.le_comap_map) :=
    Function.LeftInverse.injective (g := quotientEquiv I) fun x ↦ RingHom.congr_fun h x
  refine ⟨hinj, fun z ↦ ⟨quotientEquiv I z, ?_⟩⟩
  apply (quotientEquiv I).injective
  exact RingHom.congr_fun h _

end AlgebraicHenselization

end WeilConjectures.Etale.Henselization


