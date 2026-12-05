-- Prove2me | Definitions.hex_34.hex_09.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:15.936988+00:00
-- url     : https://prove2.me/theorems/34092a2e-6205-577f-bd14-6a1c0812804b
-- title:
--   Representability of isomorphisms with a constant sheaf
-- statement:
--   `isomReprHyp` proves `IsomReprHyp`: for every finite locally constant $L$ and finite group $M$, the sheaf of isomorphisms between $L$ and the constant sheaf $M$ is represented by a finite étale scheme.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_2d.hex_ed.Thm_WeilConjectures_TraceFormula_Finiteness_isomRepr_of_lcc
import Definitions.hex_7c.hex_ca.Def_WeilConjectures_TraceFormula_FinitenessCoverIsom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Representability of isomorphisms with a constant sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}

theorem isomReprHyp : IsomReprHyp :=
  fun _ _ hL M _ ↦ WeilConjectures.TraceFormula.Finiteness.isomRepr_of_lcc hL M

end WeilConjectures.TraceFormula.Finiteness


