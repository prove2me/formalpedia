-- Prove2me | Definitions.hex_4e.hex_b9.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorStalks
-- name    : WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorStalks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:44:19.867504+00:00
-- url     : https://prove2.me/theorems/4eb9aa61-83cc-5044-8269-3209302fdeca
-- title:
--   Stalks of $\mathbb Z/n$-module sheaves
-- statement:
--   $\mathbb Z/n$-modules have limits and satisfy AB5 (instances); `stalkForgetIso`, `stalkCoefficientEquiv`: stalks commute with forgetting the module structure; `NativeFlatStalks F`: all stalks of $F$ are flat over $\mathbb Z/n$; `stalkHomologyIso`, `stalkConeIso`: stalks commute with homology and mapping cones.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_d5.hex_a5.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (n : ℕ)
  (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology X))

/-- `ZMod n`-modules have limits. Registered as an instance. -/
instance nativeModuleHasLimits : HasLimitsOfSize.{1, 1} (ModuleCat.{1} (ZMod n)) :=
  ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}

/-- `ZMod n`-modules satisfy AB5. Registered as an instance. -/
instance nativeModuleAB5 : AB5OfSize.{0, 0} (ModuleCat.{1} (ZMod n)) where
  ofShape J _ _ := HasExactColimitsOfShape.domain_of_functor J
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})

local instance perfectParallelProjectiveCoeffTorStalksAdditive : (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance stalkAbAdditive : (Φ.sheafFiber (A := Ab.{1})).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Stalks commute with forgetting the `ZMod n`-module structure. -/
def stalkForgetIso :
    CoefficientComplex.Coefficients.forgetFunctor X n ⋙ Φ.sheafFiber (A := Ab.{1}) ≅
      Φ.sheafFiber (A := ModuleCat.{1} (ZMod n)) ⋙ forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} :=
  Φ.sheafFiberCompIso (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})

/-- The stalk of the underlying abelian sheaf as a `ZMod n`-module. -/
def stalkCoefficientEquiv (F : CoefficientComplex.Coefficients.Sheaves X n) :
    let B := (Φ.sheafFiber (A := Ab.{1})).obj
      ((CoefficientComplex.Coefficients.forgetFunctor X n).obj F)
    letI := TorsionActions.coefficientModule n B
      (TorsionActions.throughKilled (Φ.sheafFiber (A := Ab.{1})) n _
        (CoefficientComplex.Coefficients.forget_killed X n F))
    ((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).obj F) ≃ₗ[ZMod n] B := by
  let B := (Φ.sheafFiber (A := Ab.{1})).obj
    ((CoefficientComplex.Coefficients.forgetFunctor X n).obj F)
  letI := TorsionActions.coefficientModule n B
    (TorsionActions.throughKilled (Φ.sheafFiber (A := Ab.{1})) n _
      (CoefficientComplex.Coefficients.forget_killed X n F))
  let e : ((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).obj F) ≃+ B :=
    ((stalkForgetIso n Φ).app F).symm.addCommGroupIsoToAddEquiv
  exact { toAddEquiv := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }

/-- All stalks are flat over `ZMod n`. -/
def NativeFlatStalks (F : CoefficientComplex.Coefficients.Sheaves X n) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
    Module.Flat (ZMod n) (((Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{1} (ZMod n))).obj F)

/-- Stalks commute with homology. -/
def stalkHomologyIso
    (K : CochainComplex (CoefficientComplex.Coefficients.Sheaves X n) ℤ) (q : ℤ) :
    (((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).obj K).homology q ≅
      (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).obj (K.homology q) :=
  (K.sc q).mapHomologyIso (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n)))

/-- Stalks commute with mapping cones. -/
def stalkConeIso
    {K L : CochainComplex (CoefficientComplex.Coefficients.Sheaves X n) ℤ} (f : K ⟶ L) :
    ((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).obj
        (CochainComplex.mappingCone f) ≅
      CochainComplex.mappingCone
        (((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).map f) :=
  CochainComplex.mappingCone.mapHomologicalComplexIso f (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n)))

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor


