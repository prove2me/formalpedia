-- Prove2me | Definitions.hex_7e.hex_d3.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeTotalComparison
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeTotalComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:01:05.287151+00:00
-- url     : https://prove2.me/theorems/7ed3f3cc-e3b1-5290-9916-b82ab0f1dc12
-- title:
--   Global sections of the total resolution as $\mathbb Z/n$-modules
-- statement:
--   `nativeResolvedSectionsIso`: global sections of the total Godement resolution of an $n$-torsion complex, as $\mathbb Z/n$-modules, are the complex `lambdaTotal`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_e5.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeTotalAcyclic
import Definitions.hex_f6.hex_3c.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafTotalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of the total resolution as $\mathbb Z/n$-modules -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (n : ℕ) (K : Category X n) (a : ℤ) [K.obj.IsStrictlyGE a]

/-- Global sections of the total resolution as a complex of `ZMod n`-modules. -/
def nativeResolvedSectionsIso :
    ((nativeSections X n).mapHomologicalComplex (.up ℤ)).obj (nativeSheafTotal X n K) ≅
      lambdaTotal X n K :=
  zmodComplexIsoLift n
    ((Functor.mapHomologicalComplexCompIso (nativeSectionsForgetToHomIso X n) (.up ℤ)).app
        (nativeSheafTotal X n K) ≪≫
      ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (.up ℤ)).mapIso
        (nativeSheafTotalForgetIso X n K) ≪≫
      sheafTotalSectionsIso X K.obj a ≪≫ (forgetTotalIso X n K).symm)

end WeilConjectures.CurveTrace.CoefficientComplex


