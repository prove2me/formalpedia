-- Prove2me | Definitions.hex_69.hex_29.Def_WeilConjectures_TraceFormula_ProjGoodFiniteHeavy3
-- name    : WeilConjectures_TraceFormula_ProjGoodFiniteHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:38:58.856717+00:00
-- url     : https://prove2.me/theorems/692906c4-f75b-5c53-8418-85a7fd4201d8
-- title:
--   Good restriction maps pass to finite base change
-- statement:
--   If `Good g` holds and $f$ is finite, then `Good g'` holds for the base change $g'$ of $g$ along $f$ (`Good.of_finite`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e3.hex_94.Thm_WeilConjectures_P1Proper_ElemFib_isTorsionSheaf_pushforward
import Definitions.hex_a6.hex_78.Def_WeilConjectures_TraceFormula_ProjGoodFiniteHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Good restriction maps pass to finite base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Finite

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

include h in

theorem Good.of_finite [IsFinite f] (hg : Good g) : Good g' := fun G hG q ↦
  (bijective_res_push_iff h G q).2 (hg _ (WeilConjectures.P1Proper.ElemFib.isTorsionSheaf_pushforward f hG) q)

end Finite

section Iso

variable {Y₀ Y Y₀' Y' : Scheme.{u}} (g : Y₀ ⟶ Y) (g' : Y₀' ⟶ Y') (e : Y' ⟶ Y) [IsIso e]
  (e₀ : Y₀' ⟶ Y₀) [IsIso e₀] (w : g' ≫ e = e₀ ≫ g)

end Iso

end WeilConjectures.TraceFormula.Proj


