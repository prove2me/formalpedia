-- Prove2me | Definitions.hex_4a.hex_f0.Def_WeilConjectures_CurveTrace_PerfectConstantSectionsFunctoriality
-- name    : WeilConjectures_CurveTrace_PerfectConstantSectionsFunctoriality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:56.504449+00:00
-- url     : https://prove2.me/theorems/4af015c9-4ff4-54bc-bf80-78f513feb81d
-- title:
--   Pullback of global sections of constant sheaves
-- statement:
--   `constantSectionsPullback f A`: the map $\Gamma(Y,\underline A)\to\Gamma(X,\underline A)$ induced by $f:X\to Y$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of global sections of constant sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}}

/-- Pullback of global sections of a constant sheaf. -/
def constantSectionsPullback (f : X ⟶ Y) (A : Ab.{1}) :
    CompactSupportModel.sectionsFunctor.obj (const Y A) ⟶ CompactSupportModel.sectionsFunctor.obj (const X A) :=
  (Godement.sectionsPullback f).app (const Y A) ≫ CompactSupportModel.sectionsFunctor.map (constIso f A).hom

end WeilConjectures.CurveTrace


