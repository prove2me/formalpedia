-- Prove2me | Definitions.hex_6a.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfBC
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfBC
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T06:40:28.367796+00:00
-- url     : https://prove2.me/theorems/6a137417-e2e7-5f53-974e-1b2c38fbc22e
-- title:
--   Base change for pushforward with finite coefficients
-- statement:
--   Here `Sheaves Y n` is the category of étale sheaves of $\mathbb Z/n$-modules on $Y$. `coefAdj f`: $f^*\dashv f_*$ on $\mathbb Z/n$-sheaves; `baseChangeForget`, `baseChangeΛ`: the base change transformation $\pi^*g_*\to g'_*\pi'^*$ for a commutative square; `derivedBaseChangeΛ` its derived version.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_ee.Def_WeilConjectures_TraceFormula_GlueDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change for pushforward with finite coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

/-- The adjunction `f^* ⊣ f_*` on sheaves of `ℤ/n`-modules. -/
def coefAdj {X Y : Scheme.{0}} (f : Y ⟶ X) :
    coefficientPullback n f ⊣ CoefficientFibre.coefficientPushforward n f :=
  (smallEtalePullbackPushforwardAdjunction f).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (forgetFunctor X n))
    (Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Y n))
    (coefficientPullbackForgetIso n f).symm (CoefficientFibre.coefficientPushforwardForgetIso n f).symm

theorem isZero_of_isZero_ι {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {L : DerivedCategory.Plus C} (h : IsZero (DerivedCategory.Plus.ι.obj L)) : IsZero L := by
  rw [IsZero.iff_id_eq_zero]
  apply DerivedCategory.Plus.ι.map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact h.eq_of_src _ _

variable {X Y X' Y' : Scheme.{0}} (g : X ⟶ Y) (π : Y' ⟶ Y) (g' : X' ⟶ Y') (π' : X' ⟶ X)
  (H : IsPullback π' g' g π)

/-- The base change transformation, after forgetting coefficients. -/
def baseChangeForget :
    (CoefficientFibre.coefficientPushforward n g ⋙ coefficientPullback n π) ⋙ forgetFunctor Y' n ⟶
      (coefficientPullback n π' ⋙ CoefficientFibre.coefficientPushforward n g') ⋙ forgetFunctor Y' n :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (CoefficientFibre.coefficientPushforward n g) (coefficientPullbackForgetIso n π).hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (CoefficientFibre.coefficientPushforwardForgetIso n g).hom (smallEtalePullback π) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (forgetFunctor X n) (bcMap H) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (coefficientPullbackForgetIso n π').inv (smallEtalePushforward g') ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (coefficientPullback n π') (CoefficientFibre.coefficientPushforwardForgetIso n g').inv ≫
    (Functor.associator _ _ _).inv

/-- The base change transformation `π^* g_* ⟶ g'_* π'^*` on `ℤ/n`-sheaves. -/
def baseChangeΛ : CoefficientFibre.coefficientPushforward n g ⋙ coefficientPullback n π ⟶
    coefficientPullback n π' ⋙ CoefficientFibre.coefficientPushforward n g' :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Y' n)).whiskeringRight _).preimage
    (baseChangeForget n g π g' π' H)

/-- The derived base change transformation on bounded-below derived categories. -/
def derivedBaseChangeΛ :
    (CoefficientFibre.coefficientPushforward n g ⋙ coefficientPullback n π).rightDerivedFunctorPlus ⟶
      TraceFormula.Additivity.pullPlus (coefficientPullback n π') ⋙
        (CoefficientFibre.coefficientPushforward n g').rightDerivedFunctorPlus :=
  TraceFormula.Additivity.rho (coefficientPullback n π') (baseChangeΛ n g π g' π' H)

end WeilConjectures.TraceFormula.Glue


