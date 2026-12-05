-- Prove2me | Definitions.hex_55.hex_80.Def_WeilConjectures_CurveTrace_PerfectResolutionChartDerivedRepresentative
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartDerivedRepresentative
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:19:09.310434+00:00
-- url     : https://prove2.me/theorems/55804a0c-2edc-53cd-acb4-509e0c754464
-- title:
--   Representatives of objects of the derived category
-- statement:
--   `derivedRepresentative K`: a complex representing $K$, with `derivedRepresentativeIso` and `derivedRepresentativeHomologyIso`; its homology sheaves are constructible when those of $K$ are.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_1a.hex_04.Def_WeilConjectures_CurveTrace_PerfectResolutionChartStalks

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Representatives of objects of the derived category -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ResolutionChart
open CoefficientComplex.Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {n : ℕ} [IsNoetherian X]
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable (K : DerivedCategory (Sheaves X n)) (b : ℤ)

/-- A chosen complex representing an object of the derived category. -/
def derivedRepresentative : CochainComplex (Sheaves X n) ℤ := (DerivedCategory.Q (C := Sheaves X n)).objPreimage K

/-- The representative is isomorphic to the object. -/
def derivedRepresentativeIso : DerivedCategory.Q.obj (derivedRepresentative K) ≅ K :=
  (DerivedCategory.Q (C := Sheaves X n)).objObjPreimageIso K

/-- Homology of the representative as homology of the object. -/
def derivedRepresentativeHomologyIso : (derivedRepresentative K).homology b ≅
    (DerivedCategory.homologyFunctor (Sheaves X n) b).obj K :=
  ((DerivedCategory.homologyFunctorFactors (Sheaves X n) b).app (derivedRepresentative K)).symm ≪≫
    (DerivedCategory.homologyFunctor (Sheaves X n) b).mapIso (derivedRepresentativeIso K)

variable (hK : IsConstructibleTorsion ((forgetFunctor X n).obj
  ((DerivedCategory.homologyFunctor (Sheaves X n) b).obj K)))

include hK in

theorem derivedRepresentative_constructible :
    IsConstructibleTorsion ((forgetFunctor X n).obj ((derivedRepresentative K).homology b)) :=
  (isConstructibleTorsion_iso ((forgetFunctor X n).mapIso
    (derivedRepresentativeHomologyIso K b))).mpr hK

end WeilConjectures.CurveTrace.ResolutionChart


