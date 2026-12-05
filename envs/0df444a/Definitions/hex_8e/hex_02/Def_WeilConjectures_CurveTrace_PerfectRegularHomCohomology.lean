-- Prove2me | Definitions.hex_8e.hex_02.Def_WeilConjectures_CurveTrace_PerfectRegularHomCohomology
-- name    : WeilConjectures_CurveTrace_PerfectRegularHomCohomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:16:36.36588+00:00
-- url     : https://prove2.me/theorems/8e02a245-02aa-575a-b808-50356edaf346
-- title:
--   Hom out of the regular module
-- statement:
--   `regularModuleHomIso`: $\operatorname{Hom}_R(R,-)$ is the forgetful functor; `regularHomCohomologyEquiv`: hence the cohomology of $\operatorname{Hom}_R(R,K)$ is that of $K$, and finiteness or vanishing transfers.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_52.hex_ab.Def_WeilConjectures_CurveTrace_PerfectBaerCycles
import Definitions.hex_bf.hex_21.Def_WeilConjectures_CurveTrace_PerfectGroupHomBounds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Hom out of the regular module -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

variable (R : Type) [Ring R]

/-- Linear maps out of the regular module as the underlying group. -/
def regularModuleHomIso : moduleLinearHom (ModuleCat.of R R) ≅
    forget₂ (ModuleCat.{1} R) Ab.{1} :=
  NatIso.ofComponents (fun N =>
    (LinearMap.ringLmapEquivSelf R ℕ N).toAddEquiv.toAddCommGrpIso) (by
      intro N Q f
      apply AddCommGrpCat.ext
      intro u
      rfl)

variable (K : CochainComplex (ModuleCat.{1} R) ℤ) (q : ℤ)

/-- Cohomology of linear maps out of the regular module. -/
def regularHomCohomologyEquiv :
    (K.homology q) ≃+
      ((((moduleLinearHom (ModuleCat.of R R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).homology q) :=
  (((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{1} R) Ab.{1})).symm ≪≫
    (HomologicalComplex.homologyFunctor Ab.{1} (ComplexShape.up ℤ) q).mapIso
      ((NatIso.mapHomologicalComplex (regularModuleHomIso R) (ComplexShape.up ℤ)).app K).symm
    ).addCommGroupIsoToAddEquiv

theorem finite_homology_of_regular_hom
    [Finite ((((moduleLinearHom (ModuleCat.of R R)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).homology q)] : Finite (K.homology q) :=
  (regularHomCohomologyEquiv R K q).toEquiv.finite_iff.2 inferInstance

theorem zero_homology_of_regular_hom
    [Subsingleton ((((moduleLinearHom (ModuleCat.of R R)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).homology q)] : Subsingleton (K.homology q) :=
  (regularHomCohomologyEquiv R K q).toEquiv.subsingleton

end WeilConjectures.CurveTrace


