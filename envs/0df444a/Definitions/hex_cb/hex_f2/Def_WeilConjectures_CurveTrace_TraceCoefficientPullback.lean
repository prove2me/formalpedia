-- Prove2me | Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
-- name    : WeilConjectures_CurveTrace_TraceCoefficientPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:22:29.097268+00:00
-- url     : https://prove2.me/theorems/cbf20d0d-61af-5a28-8229-56659e31956f
-- title:
--   Pullback of $\mathbb Z/n$-module sheaves
-- statement:
--   Sheaves of $\mathbb Z/n$-modules are identified with abelian sheaves killed by $n$; `strictPullback`, `coefficientPullback n f`: the pullback $f^{*}$, with `inverseForgetIso` and `coefficientPullbackForgetIso` computing it on underlying abelian sheaves; it is exact and additive (instances); `liftModuleNatIso`: a natural isomorphism of underlying abelian groups lifts to $\mathbb Z/n$-modules; `coefficientStalkPullbackForgetIso`, `coefficientStalkPullbackIso`: $(f^{*}F)_s=F_{f\circ s}$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1): $f^{-1}$ is exact and $(f^{-1}G)_{\bar x}=G_{f(\bar x)}$, p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
import Definitions.hex_ed.hex_c6.Def_WeilConjectures_CurveTrace_PerfectResolutionChartDerivedTorInput

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
open CoefficientComplex.Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- Pullback of abelian sheaves killed by `n`. -/
def strictPullback : StrictSheaves X n ⥤ StrictSheaves Y n where
  obj F := ⟨(smallEtalePullback f).obj F.obj, TorsionActions.mapKilled (smallEtalePullback f) n F.obj F.property⟩
  map u := ObjectProperty.homMk ((smallEtalePullback f).map u.hom)
  map_id F := by apply ObjectProperty.hom_ext; exact (smallEtalePullback f).map_id F.obj
  map_comp u v := by apply ObjectProperty.hom_ext; exact (smallEtalePullback f).map_comp u.hom v.hom

/-- Pullback of `ZMod n`-module sheaves. -/
def coefficientPullback : Sheaves X n ⥤ Sheaves Y n :=
  (toStrict X n ⋙ strictPullback n f) ⋙ (equivalence Y n).inverse

/-- The inverse equivalence followed by forgetting. -/
def inverseForgetIso : (equivalence Y n).inverse ⋙ forgetFunctor Y n ≅ (killedSheafProperty Y n).ι :=
  (Functor.associator (equivalence Y n).inverse (toStrict Y n) (killedSheafProperty Y n).ι).symm ≪≫
    Functor.isoWhiskerRight (equivalence Y n).counitIso (killedSheafProperty Y n).ι ≪≫
      Functor.leftUnitor (killedSheafProperty Y n).ι

/-- Pullback of `ZMod n`-module sheaves on underlying abelian sheaves. -/
def coefficientPullbackForgetIso : coefficientPullback n f ⋙ forgetFunctor Y n ≅
    forgetFunctor X n ⋙ smallEtalePullback f :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (toStrict X n ⋙ strictPullback n f) (inverseForgetIso n)

/-- Pullback preserves finite colimits. Registered as an instance. -/
instance coefficientPullback_finiteColimits : PreservesFiniteColimits (coefficientPullback n f) := by
  letI : PreservesFiniteColimits (coefficientPullback n f ⋙ forgetFunctor Y n) :=
    preservesFiniteColimits_of_natIso (coefficientPullbackForgetIso n f).symm
  letI : ReflectsColimitsOfSize.{0,0} (forgetFunctor Y n) := fullyFaithful_reflectsColimits (forgetFunctor Y n)
  letI : ReflectsFiniteColimits (forgetFunctor Y n) :=
    ReflectsColimitsOfSize.reflectsFiniteColimits (forgetFunctor Y n)
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forgetFunctor Y n)
/-- Pullback preserves finite limits. Registered as an instance. -/
instance coefficientPullback_finiteLimits : PreservesFiniteLimits (coefficientPullback n f) := by
  letI : PreservesFiniteLimits (coefficientPullback n f ⋙ forgetFunctor Y n) :=
    preservesFiniteLimits_of_natIso (coefficientPullbackForgetIso n f).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forgetFunctor Y n)
/-- Pullback is additive. Registered as an instance. -/
instance coefficientPullback_additive : (coefficientPullback n f).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by simp only [rightExactFunctor_iff]; infer_instance)

/-- A natural isomorphism of underlying abelian groups lifted to `ZMod n`-modules. -/
def liftModuleNatIso {C : Type*} [Category* C]
    {F G : C ⥤ ModuleCat.{1} (ZMod n)}
    (e : F ⋙ forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} ≅
      G ⋙ forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}) : F ≅ G :=
  ((Functor.FullyFaithful.ofFullyFaithful (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).whiskeringRight C).preimageIso e

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)

/-- Stalks of a pullback, on underlying abelian groups. -/
def coefficientStalkPullbackForgetIso :
    (Scheme.pointSmallEtale (s ≫ f)).sheafFiber (A := ModuleCat.{1} (ZMod n)) ⋙
        forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} ≅
    (coefficientPullback n f ⋙ (Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{1} (ZMod n))) ⋙
        forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} :=
  (ProjectiveCoeff.Tor.stalkForgetIso n (Scheme.pointSmallEtale (s ≫ f))).symm ≪≫
    Functor.isoWhiskerLeft (forgetFunctor X n) (sheafFiberPullbackIso f s) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (coefficientPullbackForgetIso n f).symm (Scheme.pointSmallEtale s).sheafFiber ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coefficientPullback n f) (ProjectiveCoeff.Tor.stalkForgetIso n (Scheme.pointSmallEtale s)) ≪≫
    (Functor.associator _ _ _).symm

/-- Stalks of a pullback. -/
def coefficientStalkPullbackIso :
    (Scheme.pointSmallEtale (s ≫ f)).sheafFiber (A := ModuleCat.{1} (ZMod n)) ≅
      coefficientPullback n f ⋙ (Scheme.pointSmallEtale s).sheafFiber :=
  liftModuleNatIso n (coefficientStalkPullbackForgetIso n f s)

variable {T : Scheme.{0}} (t : Spec (.of Ω) ⟶ T) (α : Aut (Spec (.of Ω)))

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal


