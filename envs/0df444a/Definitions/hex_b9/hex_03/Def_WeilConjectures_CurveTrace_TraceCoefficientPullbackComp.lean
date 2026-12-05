-- Prove2me | Definitions.hex_b9.hex_03.Def_WeilConjectures_CurveTrace_TraceCoefficientPullbackComp
-- name    : WeilConjectures_CurveTrace_TraceCoefficientPullbackComp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:28:23.253037+00:00
-- url     : https://prove2.me/theorems/b903dacb-1e07-5b9c-b9c1-6472cae7e6a3
-- title:
--   Pullback of $\mathbb Z/n$-module sheaves along a composite
-- statement:
--   `coefficientPullbackCompForgetIso`, `coefficientPullbackCompIso`: for $g:Z\to Y$ and $f:Y\to X$, $(f\circ g)^{*}\cong g^{*}f^{*}$ on sheaves of $\mathbb Z/n$-modules.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_45.Def_WeilConjectures_CurveTrace_TraceCoefficientDerivedPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of $\mathbb Z/n$-module sheaves along a composite -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
open CoefficientComplex.Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

/-- Pullback along a composite, on underlying abelian sheaves. -/
def coefficientPullbackCompForgetIso :
    coefficientPullback n (g ≫ f) ⋙ forgetFunctor Z n ≅
      (coefficientPullback n f ⋙ coefficientPullback n g) ⋙ forgetFunctor Z n :=
  coefficientPullbackForgetIso n (g ≫ f) ≪≫
    Functor.isoWhiskerLeft (forgetFunctor X n) (smallEtalePullbackComp g f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (coefficientPullbackForgetIso n f).symm (smallEtalePullback g) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coefficientPullback n f) (coefficientPullbackForgetIso n g).symm ≪≫
    (Functor.associator _ _ _).symm

/-- Pullback along a composite. -/
def coefficientPullbackCompIso :
    coefficientPullback n (g ≫ f) ≅ coefficientPullback n f ⋙ coefficientPullback n g :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Z n)).whiskeringRight
    (Sheaves X n)).preimageIso (coefficientPullbackCompForgetIso n f g)

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal


