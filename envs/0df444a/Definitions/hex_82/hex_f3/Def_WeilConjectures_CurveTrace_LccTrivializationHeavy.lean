-- Prove2me | Definitions.hex_82.hex_f3.Def_WeilConjectures_CurveTrace_LccTrivializationHeavy
-- name    : WeilConjectures_CurveTrace_LccTrivializationHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:13.087159+00:00
-- url     : https://prove2.me/theorems/82f30462-1e33-5dfa-acdf-2ca1c82658c7
-- title:
--   A chosen trivializing cover of a finite locally constant sheaf
-- statement:
--   On a connected noetherian scheme every finite locally constant sheaf has a trivializing cover (`TrivializingCover.of_lcc`); `TrivializingCover.chooseOfLcc` picks one. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV): finite locally constant sheaves are represented by finite étale morphisms, p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8c.hex_19.Def_WeilConjectures_CurveTrace_LccCoverHeavy
import Definitions.hex_34.hex_09.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A chosen trivializing cover of a finite locally constant sheaf -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

variable {U : Scheme.{0}} [IsNoetherian U] [ConnectedSpace U]
  {L : SmallEtaleAbelianSheaf U}

theorem TrivializingCover.of_lcc (hL : IsFiniteLocallyConstant L) :
    Nonempty (TrivializingCover L) :=
  TrivializingCover.of_isomRepr WeilConjectures.TraceFormula.Finiteness.isomReprHyp hL

/-- A chosen trivializing cover of a finite locally constant sheaf. -/
def TrivializingCover.chooseOfLcc (hL : IsFiniteLocallyConstant L) : TrivializingCover L :=
  Classical.choice (TrivializingCover.of_lcc hL)

end WeilConjectures.CurveTrace


