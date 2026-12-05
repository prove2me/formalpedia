-- Prove2me | Definitions.hex_35.hex_b4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSingleSections
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSingleSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:00:50.875918+00:00
-- url     : https://prove2.me/theorems/35b4bc32-4668-56ac-97d9-d6b4af00418a
-- title:
--   Two descriptions of global sections of the Godement resolution
-- statement:
--   `sectionsComparisonIso X F`: the two constructions of the complex of global sections of the Godement resolution of $F$ agree.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_8b.hex_ea.Def_WeilConjectures_CurveTrace_PerfectZModComplexIsoLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Two descriptions of global sections of the Godement resolution -/

noncomputable section
set_option autoImplicit false
open CategoryTheory HomologicalComplex
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : AlgebraicGeometry.Scheme.{0}) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X)

/-- The two constructions of global sections of the Godement resolution agree. -/
def sectionsComparisonIso : (sectionsFunctor X).obj F ≅ Godement.Normalized.sections X F := by
  dsimp only [sectionsFunctor, Godement.Normalized.natSectionsFunctor, Functor.comp_obj,
    Godement.Normalized.complexFunctor, Godement.Normalized.sections, Godement.Normalized.extended]
  exact (mapExtendIso CompactSupportModel.sectionsFunctor (Godement.Normalized.complex X F)).symm

end WeilConjectures.CurveTrace.CoefficientComplex


