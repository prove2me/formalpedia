-- Prove2me | Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:26.564539+00:00
-- url     : https://prove2.me/theorems/851d7783-f584-5414-be5b-f35859eb24a3
-- title:
--   Global sections of $\mathbb Z/n$-module sheaves
-- statement:
--   `nativeSections X n`: global sections of a sheaf of $\mathbb Z/n$-modules, additive (instance); `nativeSectionsForgetIso`, `abelianSectionsEvaluationIso`, `nativeSectionsForgetToHomIso`: they forget to the global sections of the underlying abelian sheaf; `nativeDerivedGlobalSections`: their right derived functor.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
import Definitions.hex_bb.hex_ce.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsEvaluation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0}) (n : ℕ)

/-- Global sections of a sheaf of `ZMod n`-modules. -/
def nativeSections : Coefficients.Sheaves X n ⥤ ModuleCat.{1} (ZMod n) :=
  (sheafSections (smallEtaleSiteTopology X) (ModuleCat.{1} (ZMod n))).obj (op (topEtale X))

/-- Global sections of `ZMod n`-module sheaves are additive. Registered as an instance. -/
instance nativeSections_additive : (nativeSections X n).Additive where
  map_add {F H} f g := by rfl

/-- Global sections commute with forgetting the module structure. -/
def nativeSectionsForgetIso : nativeSections X n ⋙ forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} ≅
    Coefficients.forgetFunctor X n ⋙
      (sheafSections (smallEtaleSiteTopology X) Ab.{1}).obj (op (topEtale X)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro _ _ _; rfl)

/-- Global sections as maps from `ℤ` and as sections over the final object agree. -/
def abelianSectionsEvaluationIso : (CompactSupportModel.sectionsFunctor (X := X)) ≅
    (sheafSections (smallEtaleSiteTopology X) Ab.{1}).obj (op (topEtale X)) :=
  NatIso.ofComponents (fun F => globalSectionsIso F)
    (by intro F H f; exact globalSectionsIso_naturality f)

/-- Global sections of `ZMod n`-module sheaves as maps from the constant sheaf `ℤ`. -/
def nativeSectionsForgetToHomIso :
    nativeSections X n ⋙ forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1} ≅
      Coefficients.forgetFunctor X n ⋙ CompactSupportModel.sectionsFunctor :=
  nativeSectionsForgetIso X n ≪≫
    Functor.isoWhiskerLeft (Coefficients.forgetFunctor X n) (abelianSectionsEvaluationIso X).symm

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Derived global sections of `ZMod n`-module sheaves. -/
def nativeDerivedGlobalSections : DerivedCategory.Plus (Coefficients.Sheaves X n) ⥤
    DerivedCategory.Plus (ModuleCat.{1} (ZMod n)) :=
  (nativeSections X n).rightDerivedFunctorPlus

end WeilConjectures.CurveTrace.CoefficientComplex


