-- Prove2me | Definitions.hex_7b.hex_49.Def_WeilConjectures_CurveTrace_PerfectConstantGlobalSections
-- name    : WeilConjectures_CurveTrace_PerfectConstantGlobalSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:09.043387+00:00
-- url     : https://prove2.me/theorems/7b4972d5-dd8e-5967-bb1f-b822651ce95b
-- title:
--   Global sections of a constant sheaf from an element
-- statement:
--   `constantGlobalSection X A m`: the global section of $\underline A$ defined by $m\in A$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_78.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsGerm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of a constant sheaf from an element -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (A : Ab.{1})

/-- The global section of a constant sheaf given by an element. -/
def constantGlobalSection (m : A) : CompactSupportModel.sectionsFunctor.obj (const X A) :=
  (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map
    ((AddCommGrpCat.uliftZMultiplesAddEquiv A).symm m)

variable {X} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

variable {Y : Scheme.{0}} (f : X ⟶ Y)

end WeilConjectures.CurveTrace


