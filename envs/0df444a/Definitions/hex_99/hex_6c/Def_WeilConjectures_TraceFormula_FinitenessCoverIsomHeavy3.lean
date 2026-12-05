-- Prove2me | Definitions.hex_99.hex_6c.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy3
-- name    : WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:29.628942+00:00
-- url     : https://prove2.me/theorems/996c7680-f7b5-56bc-b623-c57fa7e7be9d
-- title:
--   A connected finite étale cover trivializes a locally constant sheaf
-- statement:
--   On a connected noetherian scheme $U$, every finite locally constant $L$ becomes constant, with finite value, after pullback along a finite étale surjective $U'\to U$ with $U'$ connected (`exists_finiteEtale_trivializing'`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a8.hex_f6.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivializationCovers
import Definitions.hex_34.hex_09.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A connected finite étale cover trivializes a locally constant sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}

theorem exists_finiteEtale_trivializing' {U : Scheme.{0}} [IsNoetherian U]
    [ConnectedSpace U] (L : SmallEtaleAbelianSheaf U) (hL : IsFiniteLocallyConstant L) :
    ∃ (U' : Scheme.{0}) (π : U' ⟶ U), ConnectedSpace U' ∧ IsFinite π ∧
      AlgebraicGeometry.Etale π ∧ Surjective π ∧
      ∃ M : Ab.{1}, Finite (ToType M) ∧
        Nonempty ((smallEtalePullback π).obj L ≅
          (constantSheaf (smallEtaleSiteTopology U') Ab.{1}).obj M) :=
  exists_finiteEtale_trivializing isomReprHyp L hL

end WeilConjectures.TraceFormula.Finiteness


