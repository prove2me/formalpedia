-- Prove2me | Definitions.hex_8d.hex_ce.Def_WeilConjectures_CurveTrace_PerfectSectionsEvaluation
-- name    : WeilConjectures_CurveTrace_PerfectSectionsEvaluation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:38:54.704684+00:00
-- url     : https://prove2.me/theorems/8dcee431-a62a-585d-b665-95421e091764
-- title:
--   Global sections as sections over the final object
-- statement:
--   `sectionsEvaluationIso X`: maps from $\underline{\mathbb Z}$ are sections over the final étale object, as functors.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections as sections over the final object -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale Opposite

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{0})

/-- Global sections as sections over the final étale object. -/
def sectionsEvaluationIso : CompactSupportModel.sectionsFunctor (X := X) ≅
    sectionFunctor X (op (termObj X)) :=
  NatIso.ofComponents
    (fun F => (((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).homAddEquiv
      (AddCommGrpCat.of (ULift.{1} ℤ)) F).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _)).toAddCommGrpIso)
    (by
      intro F H f
      ext a
      change AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).homEquiv _ H
          (a ≫ f)) = _
      rw [Adjunction.homEquiv_naturality_right]
      rfl)

variable (n : ℕ) (F : SmallEtaleAbelianSheaf X) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] (ρ : G →* End F)

end WeilConjectures.CurveTrace.Godement


