-- Prove2me | Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
-- name    : WeilConjectures_CurveTrace_TraceShriekBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:35:44.769856+00:00
-- url     : https://prove2.me/theorems/9c5ff95f-609a-56d9-96e2-272144a9bb55
-- title:
--   Extension by zero commutes with base change, $\mathbb Z/n$-module sheaves
-- statement:
--   For a cartesian square with $j$, $j'$ open immersions: `shriekPullbackForgetIso`, `nativeShriekPullbackIso`: $f^{*}j_!\cong j'_!p^{*}$ on sheaves of $\mathbb Z/n$-modules; `nativeShriekPullbackDerivedIso`, `nativeShriekPullbackPlusIso`: on derived and bounded-below derived categories.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_db.hex_52.Def_WeilConjectures_CurveTrace_TracePullbackHomotopyPlus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero commutes with base change, $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CompactFrobenius
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {U X V Y : Scheme.{0}}
  (j : U ⟶ X) [IsOpenImmersion j] (f : Y ⟶ X)
  (p : V ⟶ U) (j' : V ⟶ Y) [IsOpenImmersion j'] (H : IsPullback p j' j f)

/-- Base change for extension by zero on underlying abelian sheaves. -/
def shriekPullbackForgetIso :
    (nativeShriek j n ⋙ coefficientPullback n f) ⋙ forgetFunctor Y n ≅
      (coefficientPullback n p ⋙ nativeShriek j' n) ⋙ forgetFunctor Y n :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (nativeShriek j n) (coefficientPullbackForgetIso n f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (nativeShriekForgetIso j n) (smallEtalePullback f) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (forgetFunctor U n)
      (ParallelComponents.Pasting.shriekCartesianIso j f p j' H) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (coefficientPullbackForgetIso n p).symm (shriek j') ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coefficientPullback n p) (nativeShriekForgetIso j' n).symm ≪≫
    (Functor.associator _ _ _).symm

/-- Base change for extension by zero of `ZMod n`-module sheaves. -/
def nativeShriekPullbackIso : nativeShriek j n ⋙ coefficientPullback n f ≅
    coefficientPullback n p ⋙ nativeShriek j' n :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor Y n)).whiskeringRight
    (Sheaves U n)).preimageIso (shriekPullbackForgetIso n j f p j' H)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

/-- Base change for extension by zero on derived categories. -/
def nativeShriekPullbackDerivedIso :
    (nativeShriek j n).mapDerivedCategory ⋙ (coefficientPullback n f).mapDerivedCategory ≅
      (coefficientPullback n p).mapDerivedCategory ⋙ (nativeShriek j' n).mapDerivedCategory :=
  derivedCompIso (nativeShriek j n) (coefficientPullback n f) ≪≫
    derivedNatIso (nativeShriekPullbackIso n j f p j' H) ≪≫
      (derivedCompIso (coefficientPullback n p) (nativeShriek j' n)).symm

/-- Base change for extension by zero on bounded-below derived categories. -/
def nativeShriekPullbackPlusIso :
    nativeDerivedShriekPlus j n ⋙ exactDerivedPlusFunctor (coefficientPullback n f) ≅
      exactDerivedPlusFunctor (coefficientPullback n p) ⋙ nativeDerivedShriekPlus j' n :=
  NatIso.ofComponents
    (fun K => DerivedCategory.Plus.ι.preimageIso
      ((nativeShriekPullbackDerivedIso n j f p j' H).app K.obj))
    (by
      intro K L u
      apply DerivedCategory.Plus.ι.map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.app_hom]
      exact (nativeShriekPullbackDerivedIso n j f p j' H).hom.naturality u.hom)

end WeilConjectures.CurveTrace.CompactFrobenius


