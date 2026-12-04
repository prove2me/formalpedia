-- Prove2me | Definitions.hex_4b.hex_ac.Def_AlgebraicGeometry_JacobianPointModel
-- name    : AlgebraicGeometry_JacobianPointModel
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-03T12:21:42.997879+00:00
-- url     : https://prove2.me/theorems/4bac6a49-ddba-5a02-af5e-8171515665ec
-- title:
--   Picard degree and torsion from a Jacobian point model
-- statement:
--   Representing the degree-zero groups by points of a proper integral commutative group scheme gives divisibility and a finite model of torsion over algebraically closed extensions.
-- source:
--   Stacks Project, Lemma 44.6.7 and Theorem 59.24.1, https://stacks.math.columbia.edu/tag/0BA0.

import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_64.hex_54.Def_AlgebraicGeometry_ProperGroupSchemePower
import Mathlib.Algebra.Group.Torsion

noncomputable section

section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open PhilipponGroupSchemeInfinitesimal (specOver)
open PhilipponGroupSchemePower (surjective_pow_points)
open PhilipponGroupSchemeTorsionPoints (exists_finite_torsion_algebra)
open PhilipponKummerSequence (units)
open MonObj GrpObj

namespace PhilipponJacobianPicardReduction

universe u

/-- A Jacobian represents the degree-zero Picard groups on algebraically
closed extensions of the base. The Picard groups are expressed as first
étale cohomology of units, and the degree maps are surjective. -/
def HasJacobianPointModel {K : Type u} [Field K] {X : Scheme.{u}} (r : X ⟶ Spec (.of K)) : Prop :=
  ∃ (J : Over (Spec (.of K))) (hGrp : GrpObj J),
    letI := hGrp
    ∃ (hComm : IsCommMonObj J) (_ : IsProper J.hom) (_ : IsIntegral J.left),
      letI := hComm
      ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra K L] {Y : Scheme.{u}}
        (s : Y ⟶ Spec (.of L)) (a : Y ⟶ X),
        IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap K L))) r →
        ∃ (d : (units Y).H 1 →+ ℤ), Function.Surjective d ∧ Nonempty (d.ker ≃+ Additive (specOver K L ⟶ J))

private def torsionEquiv {A M : Type*} [AddCommGroup A] [CommGroup M]
    (d : A →+ ℤ) (e : d.ker ≃+ Additive M) (n : ℕ) (hn : n ≠ 0) :
    {x : A // n • x = 0} ≃ {t : M // t ^ n = 1} := by
  let toKer (x : {x : A // n • x = 0}) : d.ker := ⟨x.val, by
    have h : n • d x.val = 0 := by rw [← map_nsmul, x.property, map_zero]
    exact (nsmul_eq_zero_iff_right hn).mp h⟩
  refine
    { toFun := fun x => ⟨(e (toKer x)).toMul, ?_⟩
      invFun := fun t => ⟨e.symm (Additive.ofMul t.val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hx : n • toKer x = 0 := Subtype.ext x.property
    change n • e (toKer x) = 0
    rw [← map_nsmul, hx, map_zero]
  · have ht : n • Additive.ofMul t.val = 0 := t.property
    have h : n • e.symm (Additive.ofMul t.val) = 0 := by rw [← map_nsmul, ht, map_zero]
    exact congrArg Subtype.val h
  · intro x
    apply Subtype.ext
    exact congrArg (fun y : d.ker => y.val) (e.symm_apply_apply (toKer x))
  · intro t
    exact Subtype.ext (congrArg Additive.toMul (e.apply_symm_apply (Additive.ofMul t.val)))

private theorem baseAsExtension {K : Type u} [Field K] {X : Scheme.{u}} (r : X ⟶ Spec (.of K)) :
    IsPullback r (𝟙 X) (Spec.map (CommRingCat.ofHom (algebraMap K K))) r := by
  change IsPullback r (𝟙 X) (Spec.map (𝟙 (CommRingCat.of K))) r
  rw [Spec.map_id]
  exact (IsPullback.id_horiz r).flip

/-- A Jacobian point model gives a surjective degree map whose kernel is
divisible by each integer invertible in the base field. -/
theorem exists_divisible_degree_kernel {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (r : X ⟶ Spec (.of K)) (h : HasJacobianPointModel r)
    (n : ℕ) (hn : (n : K) ≠ 0) :
    ∃ (d : (units X).H 1 →+ ℤ), Function.Surjective d ∧ ∀ x, d x = 0 → ∃ y, n • y = x := by
  obtain ⟨J, hGrp, hComm, hProper, hInt, hPts⟩ := h
  let : GrpObj J := hGrp
  let : IsCommMonObj J := hComm
  let : IsProper J.hom := hProper
  let : IsIntegral J.left := hInt
  obtain ⟨d, hsur, ⟨e⟩⟩ := hPts K r (𝟙 X) (baseAsExtension r)
  refine ⟨d, hsur, fun x hx => ?_⟩
  let z : d.ker := ⟨x, hx⟩
  obtain ⟨t, ht⟩ := surjective_pow_points J n hn (e z).toMul
  let y := e.symm (Additive.ofMul t)
  refine ⟨y.val, ?_⟩
  have hdiv : n • y = z := by
    apply e.injective
    rw [map_nsmul]
    change n • e (e.symm (Additive.ofMul t)) = e z
    rw [e.apply_symm_apply]
    exact ht
  exact congrArg Subtype.val hdiv

/-- The finite kernel on a Jacobian point model supplies the same algebra
of torsion points over the ground field and over its extension. -/
theorem exists_finite_torsion_model {K E : Type u} [Field K] [IsAlgClosed K]
    [Field E] [IsAlgClosed E] [Algebra K E]
    {X Y : Scheme.{u}} (r : X ⟶ Spec (.of K)) (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap K E))) r)
    (hJ : HasJacobianPointModel r) (n : ℕ) (hn : (n : K) ≠ 0) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : Module.Finite K A),
      Nonempty ({x : (units X).H 1 // n • x = 0} ≃ (A →ₐ[K] K)) ∧
      Nonempty ({y : (units Y).H 1 // n • y = 0} ≃ (A →ₐ[K] E)) := by
  obtain ⟨J, hGrp, hComm, hProper, hInt, hPts⟩ := hJ
  let : GrpObj J := hGrp
  let : IsCommMonObj J := hComm
  let : IsProper J.hom := hProper
  obtain ⟨dK, _, ⟨eK⟩⟩ := hPts K r (𝟙 X) (baseAsExtension r)
  obtain ⟨dE, _, ⟨eE⟩⟩ := hPts E s a h
  have hn' : n ≠ 0 := fun h => hn (h ▸ Nat.cast_zero)
  obtain ⟨A, _, _, _, hA⟩ := exists_finite_torsion_algebra J n hn
  obtain ⟨tK⟩ := hA K
  obtain ⟨tE⟩ := hA E
  exact ⟨A, inferInstance, inferInstance, inferInstance,
    ⟨(torsionEquiv dK eK n hn').trans tK⟩, ⟨(torsionEquiv dE eE n hn').trans tE⟩⟩

end PhilipponJacobianPicardReduction
end


end


