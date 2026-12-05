-- Prove2me | Definitions.hex_3f.hex_fc.Def_WeilConjectures_TraceFormula_GlueCtfClosed
-- name    : WeilConjectures_TraceFormula_GlueCtfClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T06:40:08.27444+00:00
-- url     : https://prove2.me/theorems/3ffc5eb4-1e7d-5c5b-9d71-c4eb4bd1a26b
-- title:
--   Exact functors on derived categories and closed pushforward on stalks
-- statement:
--   - For an exact functor $G$, the unit of $RG$ is an isomorphism and $RG\cong G$ on $D^+$ (`rightDerivedPlusIsoOfExactGen`, `rightDerivedPlusIsoOfExact`).
--   - For a closed immersion $i$, the stalk of $i_*$ at $i\circ t$ is the stalk at $t$, for abelian and $\mathbb Z/n$-coefficients (`closedPushforwardFibreNatIso`, `coefPushFibreIso`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_ee.Def_WeilConjectures_TraceFormula_GlueDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exact functors on derived categories and closed pushforward on stalks -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

local instance pointFibreAdditiveCtfClosed {Y : Scheme.{0}}
    (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology Y)) :
    (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem isIso_rightDerivedFunctorPlusUnit_of_exact (H : HomotopyCategory.Plus C) :
    IsIso (G.rightDerivedFunctorPlusUnit.app H) := by
  obtain ⟨K, hK⟩ := H
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  obtain ⟨a, ha⟩ := (HomotopyCategory.plus_quotient_obj_iff _).mp hK
  let C' : CochainComplex.Plus C := ⟨K, a, ha⟩
  change IsIso (G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj C'))
  have : C'.obj.IsStrictlyGE a := ha
  obtain ⟨L, _, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective C' a
  have : QuasiIso f.hom := (HomologicalComplex.mem_quasiIso_iff _).1 hf
  have (q : ℤ) : Injective (((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj.X q) :=
    (L.obj.X q).2
  exact G.isIso_rightDerivedFunctorPlusUnit_app_quotient_obj f

/-- For an exact functor `G`, `RG ≅ G` on bounded-below derived categories. -/
def rightDerivedPlusIsoOfExactGen (M : DerivedCategory.Plus C) :
    DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj M) ≅
      G.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj M) :=
  let H := DerivedCategory.Plus.Qh.objPreimage M
  let e := DerivedCategory.Plus.Qh.objObjPreimageIso M
  have := isIso_rightDerivedFunctorPlusUnit_of_exact G H
  DerivedCategory.Plus.ι.mapIso (G.rightDerivedFunctorPlus.mapIso e.symm) ≪≫
    DerivedCategory.Plus.ι.mapIso (asIso (G.rightDerivedFunctorPlusUnit.app H)).symm ≪≫
    (G.mapDerivedCategoryFactorsh.app ((HomotopyCategory.Plus.ι _).obj H)).symm ≪≫
    G.mapDerivedCategory.mapIso (DerivedCategory.Plus.ι.mapIso e)

end Exact

/-- `rightDerivedPlusIsoOfExactGen` for functors between categories of `ℤ/n`-sheaves. -/
abbrev rightDerivedPlusIsoOfExact {Y Y' : Scheme.{0}} (G : Sheaves Y n ⥤ Sheaves Y' n)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (M : DerivedCategory.Plus (Sheaves Y n)) :
    DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj M) ≅
      G.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj M) :=
  rightDerivedPlusIsoOfExactGen G M

/-- The stalk of `i_* F` at `t ≫ i` is the stalk of `F` at `t`, for a closed immersion `i`. -/
def closedPushforwardFibreNatIso {X V : Scheme.{0}} (i : X ⟶ V) [IsClosedImmersion i]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ X) :
    smallEtalePushforward i ⋙ (Scheme.pointSmallEtale (t ≫ i)).sheafFiber (A := Ab.{1}) ≅
      (Scheme.pointSmallEtale t).sheafFiber (A := Ab.{1}) :=
  Functor.isoWhiskerLeft (smallEtalePushforward i) (sheafFiberPullbackIso i t) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (smallEtalePullbackPushforwardAdjunction i).counit)
      ((Scheme.pointSmallEtale t).sheafFiber (A := Ab.{1})) ≪≫
    Functor.leftUnitor _

/-- The same identification for sheaves of `ℤ/n`-modules. -/
def coefPushFibreIso {X V : Scheme.{0}} (i : X ⟶ V) [IsClosedImmersion i]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ X) :
    CoefficientFibre.coefficientPushforward n i ⋙
        (Scheme.pointSmallEtale (t ≫ i)).sheafFiber (A := ModuleCat.{1} (ZMod n)) ≅
      (Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{1} (ZMod n)) :=
  liftModuleNatIso n (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (CoefficientFibre.coefficientPushforward n i)
      (ProjectiveCoeff.Tor.stalkForgetIso n (Scheme.pointSmallEtale (t ≫ i))).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (CoefficientFibre.coefficientPushforwardForgetIso n i)
      ((Scheme.pointSmallEtale (t ≫ i)).sheafFiber (A := Ab.{1})) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (forgetFunctor X n) (closedPushforwardFibreNatIso i t) ≪≫
    ProjectiveCoeff.Tor.stalkForgetIso n (Scheme.pointSmallEtale t))

end WeilConjectures.TraceFormula.Glue


