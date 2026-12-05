-- Prove2me | Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:29.198391+00:00
-- url     : https://prove2.me/theorems/53036833-011b-5dc4-a005-ab7f6f332dd0
-- title:
--   Sheaves of $\mathbb Z/n$-modules form a Grothendieck abelian category
-- statement:
--   Forgetful functors from $\mathbb Z/n$-modules preserve filtered colimits; $\mathbb Z/n$-modules satisfy AB5 and are Grothendieck abelian; étale sheaves of $\mathbb Z/n$-modules have sheafification and are Grothendieck abelian, hence have enough injectives (instances).
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheaves of $\mathbb Z/n$-modules form a Grothendieck abelian category -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0}) (n : ℕ)

theorem nativeModuleForget_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{1,1} (forget (ModuleCat.{1} (ZMod n))) :=
  comp_preservesFilteredColimits.{1,1} (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}) (forget Ab.{1})

local instance nativeCoefficientModule_limits : HasLimitsOfSize.{1,1} (ModuleCat.{1} (ZMod n)) :=
  ModuleCat.hasLimitsOfSize.{1,1,1,0}

local instance nativeCoefficientModule_colimits : HasColimitsOfSize.{1,1} (ModuleCat.{1} (ZMod n)) :=
  ModuleCat.hasColimitsOfSize.{1,0,1,1} (ZMod n)

/-- `ZMod n`-modules satisfy AB5. Registered as an instance. -/
instance nativeCoefficientModule_ab5 : AB5OfSize.{1,1} (ModuleCat.{1} (ZMod n)) where
  ofShape J _ _ :=
    HasExactColimitsOfShape.domain_of_functor (C := ModuleCat.{1} (ZMod n)) (D := Ab.{1}) J
      (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})

/-- `ZMod n`-modules form a Grothendieck abelian category. Registered as an instance. -/
instance nativeCoefficientModule_grothendieck :
    IsGrothendieckAbelian.{1} (ModuleCat.{1} (ZMod n)) where

/-- Étale presheaves of `ZMod n`-modules can be sheafified. Registered as an instance. -/
instance nativeModuleSheaf_hasSheafify :
    HasSheafify (smallEtaleSiteTopology X) (ModuleCat.{1} (ZMod n)) := by
  letI := nativeModuleForget_preservesFilteredColimits n
  letI : HasLimitsOfSize.{1,1} (ModuleCat.{1} (ZMod n)) :=
    ModuleCat.hasLimitsOfSize.{1,1,1,0}
  letI : ∀ (P : X.Etaleᵒᵖ ⥤ ModuleCat.{1} (ZMod n))
      (U : X.Etale) (S : (smallEtaleSiteTopology X).Cover U),
      HasMultiequalizer (S.index P) := fun _ _ _ => inferInstance
  letI : ∀ (U : X.Etale), HasColimitsOfShape
      ((smallEtaleSiteTopology X).Cover U)ᵒᵖ (ModuleCat.{1} (ZMod n)) :=
    fun _ => inferInstance
  letI : ∀ (U : X.Etale), PreservesColimitsOfShape
      ((smallEtaleSiteTopology X).Cover U)ᵒᵖ
      (forget (ModuleCat.{1} (ZMod n))) := fun _ => inferInstance
  letI : ∀ {U : X.Etale} (S : (smallEtaleSiteTopology X).Cover U),
      PreservesLimitsOfShape (WalkingMulticospan S.shape)
      (forget (ModuleCat.{1} (ZMod n))) := fun _ => inferInstance
  infer_instance

/-- Étale sheaves of `ZMod n`-modules form a Grothendieck abelian category. Registered as an instance. -/
instance nativeModuleSheaf_grothendieck : IsGrothendieckAbelian.{1} (Coefficients.Sheaves X n) := by
  letI := nativeModuleForget_preservesFilteredColimits n
  letI : HasLimitsOfSize.{1,1} (ModuleCat.{1} (ZMod n)) :=
    ModuleCat.hasLimitsOfSize.{1,1,1,0}
  have : EssentiallySmall.{1} (SmallEtaleSite X) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1}
    (smallEtaleSiteTopology X) (ModuleCat.{1} (ZMod n))

end WeilConjectures.CurveTrace.CoefficientComplex


