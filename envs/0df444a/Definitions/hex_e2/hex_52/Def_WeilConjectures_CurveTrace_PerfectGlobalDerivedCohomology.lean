-- Prove2me | Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
-- name    : WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:39:04.679498+00:00
-- url     : https://prove2.me/theorems/e252f70e-a211-5529-a9a9-156503336685
-- title:
--   Derived global sections and étale cohomology
-- statement:
--   `globalDerivedIso A`: derived global sections of $A$ as the global complex of its injective resolution; `globalDerivedCohomologyEquiv A q`: their $q$-th cohomology is $H^q(X,A)$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived global sections and étale cohomology -/

noncomputable section
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CompactSupportModel

variable {X : Scheme.{0}}

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- Derived global sections as the global complex of the chosen resolution. -/
def globalDerivedIso (A : SmallEtaleAbelianSheaf X) :
    DerivedCategory.Plus.ι.obj (derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus A))) ≅
        DerivedCategory.Q.obj (globalComplex A) :=
  DerivedResolution.resolutionIso (resolution A) sectionsFunctor ≪≫
    DerivedCategory.Q.mapIso (homSingleIso _ (resolution A).cochainComplex).symm

/-- Cohomology of derived global sections as étale cohomology. -/
def globalDerivedCohomologyEquiv (A : SmallEtaleAbelianSheaf X) (q : ℕ) :
    (DerivedCategory.Plus.homologyFunctor Ab.{1} (q : ℤ)).obj
        (derivedGlobalSections.obj (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus A))) ≃+
      A.H q :=
  (((DerivedCategory.homologyFunctor Ab.{1} (q : ℤ)).mapIso (globalDerivedIso A) ≪≫
    (DerivedCategory.homologyFunctorFactors Ab.{1} (q : ℤ)).app (globalComplex A)).addCommGroupIsoToAddEquiv).trans
      (globalCohomologyEquiv A q)

end WeilConjectures.CurveTrace.CompactSupportModel


