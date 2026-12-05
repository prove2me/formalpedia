-- Prove2me | Definitions.hex_96.hex_09.Def_WeilConjectures_PoincareDuality_CurveDualityCurveKummer
-- name    : WeilConjectures_PoincareDuality_CurveDualityCurveKummer
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:22:19.965988+00:00
-- url     : https://prove2.me/theorems/9609f520-da03-56b9-b37d-7cb90961968a
-- title:
--   Divisors of rational functions on a curve
-- statement:
--   `unitDivHom c`: the divisor map from units of the function field to divisors on the $K$-points.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_63.Def_WeilConjectures_PoincareDuality_CurveDualityKummerH1
import Definitions.hex_c2.hex_05.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Divisors of rational functions on a curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.KummerRows

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]

include c in
/-- Units of the function field as global sections of the pushed-forward unit sheaf. -/
private def globalUnitEquiv : Additive X.functionFieldˣ ≃+
    ToType ((Gpush X).obj.obj (op (termObj X))) := by
  let φ := Units.map ((pullback.snd (termObj X).hom (genericMap X)).appTop.hom.comp
    (Scheme.ΓSpecIso X.functionField).inv.hom).toMonoidHom
  let V := (smallEtaleBaseChange (genericMap X)).obj (termObj X)
  let f : Additive X.functionFieldˣ →+ ToType ((Gpush X).obj.obj (op (termObj X))) :=
    { toFun := fun x => globalUnit X x.toMul
      map_zero' := by
        change Gm.mk (Spec X.functionField) (U := V) (φ 1) = _
        rw [map_one] <;> rfl
      map_add' := fun x y => by
        change Gm.mk (Spec X.functionField) (U := V) (φ (x.toMul * y.toMul)) = _
        rw [map_mul] <;> rfl }
  refine AddEquiv.ofBijective f ⟨?_, globalUnit_surjective c⟩
  intro x y h
  change globalUnit X x.toMul = globalUnit X y.toMul at h
  haveI := isIso_termSnd (X := X)
  let g := pullback.snd (termObj X).hom (genericMap X)
  haveI : IsIso g.appTop := inferInstanceAs (IsIso (Scheme.Γ.map g.op))
  have h' := congrArg (Gm.unit _) h
  simp only [globalUnit, Gm.unit_mk] at h'
  apply Additive.toMul.injective
  apply Units.ext
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso X.functionField).inv).injective
    ((ConcreteCategory.bijective_of_isIso g.appTop).injective (congrArg Units.val h'))

/-- The divisor of a rational function, as a homomorphism to divisors on the `K`-points. -/
def unitDivHom : Additive X.functionFieldˣ →+ (Points c →₀ ℤ) :=
  (globalDivEquiv c).toAddMonoidHom.comp
    (((divMap c).hom.app (op (termObj X))).hom.comp (globalUnitEquiv c).toAddMonoidHom)

@[simp] theorem unitDivHom_apply (x : Additive X.functionFieldˣ) :
    unitDivHom c x = unitDiv c x.toMul := rfl

end WeilConjectures.PoincareDuality.OpenDivisors


