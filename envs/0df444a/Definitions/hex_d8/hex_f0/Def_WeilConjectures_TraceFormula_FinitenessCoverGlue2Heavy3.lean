-- Prove2me | Definitions.hex_d8.hex_f0.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy3
-- name    : WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:12:36.314051+00:00
-- url     : https://prove2.me/theorems/d8f08d31-bba4-59ff-a417-08fdc91d6fb5
-- title:
--   Global representing object of frames
-- statement:
--   For $L$ locally framed with values in a finite $M_0$, there is a representing object of frames over the whole of $X$ (`relRepr_global`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a1.hex_4e.Thm_WeilConjectures_TraceFormula_Finiteness_zG_injective
import Theorems.hex_7a.hex_8c.Thm_WeilConjectures_TraceFormula_Finiteness_zG_surjective
import Definitions.hex_46.hex_42.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global representing object of frames -/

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

include hL in

theorem relRepr_global : Nonempty (RelRepr L M₀ (topEtale X)) :=
  ⟨⟨PG hL, toTop _, zG hL, isFrame_zG hL, fun t₁ t₂ _ h ↦ WeilConjectures.TraceFormula.Finiteness.zG_injective hL t₁ t₂ h,
    fun w f hf ↦ by
      obtain ⟨t, ht⟩ := WeilConjectures.TraceFormula.Finiteness.zG_surjective hL f hf
      exact ⟨t, toTop_unique _ _, ht⟩,
    (inferInstance : IsFinite (pG hL))⟩⟩

end WeilConjectures.TraceFormula.Finiteness


