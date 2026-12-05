-- Prove2me | Definitions.hex_0d.hex_fc.Def_WeilConjectures_CurveTrace_TraceSectionsPullback
-- name    : WeilConjectures_CurveTrace_TraceSectionsPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:24:53.246884+00:00
-- url     : https://prove2.me/theorems/0dfc64f9-5ec2-5de3-8cb2-69f34fcc73ed
-- title:
--   Global sections invariant under pullback by an isomorphism
-- statement:
--   `sectionsPullbackForgetIso`, `nativeSectionsPullbackIso`: for an isomorphism $f:X\to Y$, $\Gamma(Y,-)\cong\Gamma(X,f^{*}-)$ on sheaves of $\mathbb Z/n$-modules.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections invariant under pullback by an isomorphism -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CompactFrobenius
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

/-- Sections after pullback, on underlying abelian groups. -/
def sectionsPullbackForgetIso :
    nativeSections Y n ⋙ forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} ≅
      (coefficientPullback n f ⋙ nativeSections X n) ⋙
        forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} :=
  nativeSectionsForgetToHomIso Y n ≪≫
    Functor.isoWhiskerLeft (forgetFunctor Y n) (asIso (Godement.sectionsPullback f)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (coefficientPullbackForgetIso n f).symm
      (CompactSupportModel.sectionsFunctor (X := X)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coefficientPullback n f) (nativeSectionsForgetToHomIso X n).symm ≪≫
    (Functor.associator _ _ _).symm

/-- Global sections invariant under pullback by an isomorphism. -/
def nativeSectionsPullbackIso :
    nativeSections Y n ≅ coefficientPullback n f ⋙ nativeSections X n :=
  liftModuleNatIso n (sectionsPullbackForgetIso n f)

end WeilConjectures.CurveTrace.CompactFrobenius


