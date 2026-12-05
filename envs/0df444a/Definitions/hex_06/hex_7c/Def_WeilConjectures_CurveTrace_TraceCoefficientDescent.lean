-- Prove2me | Definitions.hex_06.hex_7c.Def_WeilConjectures_CurveTrace_TraceCoefficientDescent
-- name    : WeilConjectures_CurveTrace_TraceCoefficientDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:24:37.505423+00:00
-- url     : https://prove2.me/theorems/067c8ec1-f98c-5a11-aefd-986850164a28
-- title:
--   Pullback along a self-map over the base
-- statement:
--   `coefficientDescentForgetIso`, `coefficientDescentIso`: for $f:Y\to Y$ with $\pi\circ f=\pi$, $f^{*}\pi^{*}\cong\pi^{*}$ on sheaves of $\mathbb Z/n$-modules.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback along a self-map over the base -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
open CoefficientComplex.Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {X Y : Scheme.{0}} (π : Y ⟶ X) (f : End Y) (h : f ≫ π = π)

/-- Pullback along a self-map over the base, on underlying abelian sheaves. -/
def coefficientDescentForgetIso :
    (coefficientPullback n π ⋙ coefficientPullback n f) ⋙ forgetFunctor Y n ≅
      coefficientPullback n π ⋙ forgetFunctor Y n :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coefficientPullback n π) (coefficientPullbackForgetIso n f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (coefficientPullbackForgetIso n π) (smallEtalePullback f) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (forgetFunctor X n)
      ((smallEtalePullbackComp f π).symm ≪≫ eqToIso (congrArg smallEtalePullback h)) ≪≫
    (coefficientPullbackForgetIso n π).symm

/-- Pullback along a self-map over the base. -/
def coefficientDescentIso :
    coefficientPullback n π ⋙ coefficientPullback n f ≅ coefficientPullback n π :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Y n)).whiskeringRight
    (Sheaves X n)).preimageIso (coefficientDescentForgetIso n π f h)

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (c : X ⟶ Spec (.of k))

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal


