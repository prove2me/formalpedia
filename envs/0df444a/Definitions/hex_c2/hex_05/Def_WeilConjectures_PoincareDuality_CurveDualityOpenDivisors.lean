-- Prove2me | Definitions.hex_c2.hex_05.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisors
-- name    : WeilConjectures_PoincareDuality_CurveDualityOpenDivisors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:19:17.222102+00:00
-- url     : https://prove2.me/theorems/c2055900-caf9-5eeb-a0a9-57c780547517
-- title:
--   Points and divisors of an open subcurve
-- statement:
--   For an open immersion $j:U\to X$ over $K$: `Points c` the $K$-points; `point` the inclusion of points of $U$, `restrict` restriction of divisors; `fieldIso` the identification of function fields; `unitDiv f` the divisor of $f$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2d.hex_b3.Def_WeilConjectures_CurveTrace_TwistRootFrameComponent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Points and divisors of an open subcurve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace.Twist

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

/-- The `K`-points of `X`. -/
abbrev Points {K : Type} [Field K] {X : Scheme.{0}} (c : X ⟶ Spec (.of K)) :=
  (etalePt (kPts c)).obj (termObj X)

section Points

variable {K : Type} [Field K] {X U : Scheme.{0}} (c : X ⟶ Spec (.of K))
  (j : U ⟶ X) [IsOpenImmersion j]

/-- A `K`-point of `U` as a `K`-point of `X`. -/
def point (x : Points (j ≫ c)) : Points c :=
  ⟨x.val ≫ j, by
    change ((x.val ≫ j) ≫ 𝟙 X) ≫ c = 𝟙 _
    rw [Category.comp_id, Category.assoc]
    exact (toSection (j ≫ c) x).property⟩

theorem point_injective : Function.Injective (point c j) := by
  intro x y h
  apply Subtype.ext
  apply (cancel_mono j).mp
  exact congrArg Subtype.val h

/-- Restriction of divisors from `X` to `U`. -/
def restrict : (Points c →₀ ℤ) →+ (Points (j ≫ c) →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (point_injective c j)

end Points

section Orders

variable {K : Type} [Field K] [IsAlgClosed K] {X U : Scheme.{0}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]

/-- The open immersion sends the generic point of `U` to that of `X`. -/
abbrev genericEq : j (genericPoint U) = genericPoint X := genericPoint_eq_of_isOpenImmersion j

/-- The function fields of `X` and `U` are isomorphic. -/
def fieldIso : X.functionField ≃+* U.functionField :=
  (asIso (gff j (genericEq j))).commRingCatIsoToRingEquiv

theorem fieldIso_base (a : K) :
    fieldIso j (AlgebraicCurve.baseToFunctionField c a) =
      AlgebraicCurve.baseToFunctionField (j ≫ c) a :=
  gff_base j (genericEq j) c a

theorem stalkToFF (x : U) (s : X.presheaf.stalk (j x)) :
    fieldIso j (algebraMap (X.presheaf.stalk (j x)) X.functionField s) =
      algebraMap (U.presheaf.stalk x) U.functionField (j.stalkMap x s) := by
  have h :
      X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (trivial : j x ∈ (⊤ : Set X)))
          ≫ gff j (genericEq j) =
        j.stalkMap x ≫ U.presheaf.stalkSpecializes
          ((genericPoint_spec U).specializes (trivial : x ∈ (⊤ : Set U))) := by
    unfold gff
    rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
    exact Scheme.Hom.stalkSpecializes_stalkMap j (genericPoint U) x _
  exact congrArg (fun f => f.hom s) h

variable [SmoothOfRelativeDimension 1 (j ≫ c)]

private theorem place_transport (u : Points (j ≫ c)) :
    letI := ffAlg c
    letI := ffAlg (j ≫ c)
    Curve.Place.transport (RingEquiv.refl K) (fieldIso j) (fieldIso_base c j)
      (placeOf c (point c j u)) = placeOf (j ≫ c) u := by
  letI := ffAlg c
  letI := ffAlg (j ≫ c)
  let x := u.val (default : Spec (.of K))
  have hs : IsIso (j.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap (f := j)).1 inferInstance |>.2 x
  apply AlgebraicCurve.Place.ext
  ext z
  rw [Curve.Place.transport_toValuationSubring, ValuationSubring.mem_comap]
  change (fieldIso j).symm z ∈ (placeOf c (point c j u)).toValuationSubring.toSubring ↔
    z ∈ (placeOf (j ≫ c) u).toValuationSubring.toSubring
  rw [← placeOf_spec, ← placeOf_spec]
  change (fieldIso j).symm z ∈ (algebraMap (X.presheaf.stalk (j x)) X.functionField).range ↔
    z ∈ (algebraMap (U.presheaf.stalk x) U.functionField).range
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨j.stalkMap x s, ?_⟩
    rw [← stalkToFF j x s, hs, RingEquiv.apply_symm_apply]
  · rintro ⟨t, ht⟩
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (j.stalkMap x)).surjective t
    refine ⟨s, ?_⟩
    rw [← ht, ← stalkToFF j x s, RingEquiv.symm_apply_apply]

theorem ord_restrict (u : Points (j ≫ c)) (f : X.functionField) :
    letI := ffAlg c
    letI := ffAlg (j ≫ c)
    (placeOf (j ≫ c) u).ord (fieldIso j f) = (placeOf c (point c j u)).ord f := by
  letI := ffAlg c
  letI := ffAlg (j ≫ c)
  rw [← place_transport c j u]
  exact Curve.Place.ord_transport (RingEquiv.refl K) (fieldIso j) (fieldIso_base c j) _ f

end Orders

section Divisor

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]

/-- The divisor of a rational function on `X`. -/
def unitDiv (f : X.functionFieldˣ) : Points c →₀ ℤ :=
  globalDivEquiv c ((divMap c).hom.app (op (termObj X)) (globalUnit X f))

variable {U : Scheme.{0}} [IsIntegral U] [CompactSpace U] (j : U ⟶ X)
  [IsOpenImmersion j] [SmoothOfRelativeDimension 1 (j ≫ c)]

end Divisor

end WeilConjectures.PoincareDuality.OpenDivisors


