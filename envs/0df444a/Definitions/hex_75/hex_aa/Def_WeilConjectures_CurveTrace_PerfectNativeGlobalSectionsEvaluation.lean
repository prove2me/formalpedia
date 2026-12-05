-- Prove2me | Definitions.hex_75.hex_aa.Def_WeilConjectures_CurveTrace_PerfectNativeGlobalSectionsEvaluation
-- name    : WeilConjectures_CurveTrace_PerfectNativeGlobalSectionsEvaluation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:35.724434+00:00
-- url     : https://prove2.me/theorems/75aaafdf-30cf-50c6-8b80-51628d6b47bf
-- title:
--   Global sections as sections over the categorical final object
-- statement:
--   `nativeGlobalSectionsEquiv F`: maps from $\underline{\mathbb Z}$ to $F$ are the sections of $F$ over the final object of the small étale site.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_ce.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsEvaluation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections as sections over the categorical final object -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite AddCommGrpCat
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X)

/-- Maps from the constant sheaf `ℤ` as sections over the final object of the site. -/
def nativeGlobalSectionsEquiv : ToType (CompactSupportModel.sectionsFunctor.obj F) ≃+
    ToType (F.obj.obj (op (⊤_ SmallEtaleSite X))) :=
  AddEquiv.trans
    ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} terminalIsTerminal).homAddEquiv _ F)
    (uliftZMultiplesAddEquiv _)

end WeilConjectures.CurveTrace


