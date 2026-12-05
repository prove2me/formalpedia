-- Prove2me | Definitions.hex_46.hex_42.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy2
-- name    : WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:36.001148+00:00
-- url     : https://prove2.me/theorems/4642b723-f26a-599d-8096-1632b7b90b9a
-- title:
--   The glued section is a frame
-- statement:
--   `zG` is a frame of $L$ over `PG` (`isFrame_zG`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_78.hex_6a.Thm_WeilConjectures_TraceFormula_Finiteness_IsFrame_of_cover
import Definitions.hex_d7.hex_66.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The glued section is a frame -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
  [Finite M₀] (hL : LocFramed L M₀)

lemma isFrame_zG : IsFrame (zG hL) :=
  WeilConjectures.TraceFormula.Finiteness.IsFrame.of_cover _ (jV hL) (jV_cov hL) fun V ↦ by rw [zG_jV]; exact (RV hL V).frame

end WeilConjectures.TraceFormula.Finiteness


