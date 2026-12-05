-- Prove2me | Definitions.hex_8c.hex_19.Def_WeilConjectures_CurveTrace_LccCoverHeavy
-- name    : WeilConjectures_CurveTrace_LccCoverHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:46:27.436149+00:00
-- url     : https://prove2.me/theorems/8c19c271-643e-5ebb-bfcf-a0370d234ed7
-- title:
--   Finite locally constant sheaves have trivializing covers
-- statement:
--   On a connected noetherian scheme, given the representability of isomorphisms of finite locally constant sheaves with constant ones, every finite locally constant sheaf has a trivializing cover (`TrivializingCover.of_isomRepr`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.8 (tag 09BF): on a connected scheme a locally constant sheaf is locally isomorphic to a fixed constant sheaf, p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_a8.hex_f6.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivializationCovers
import Definitions.hex_1a.hex_47.Def_WeilConjectures_CurveTrace_LccCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite locally constant sheaves have trivializing covers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale.LocConstU
open WeilConjectures.Etale

variable {U : Scheme.{0}}

variable {L : SmallEtaleAbelianSheaf U}

theorem TrivializingCover.of_isomRepr (hR : IsomReprHyp) [IsNoetherian U] [ConnectedSpace U]
    (hL : IsFiniteLocallyConstant L) : Nonempty (TrivializingCover L) := by
  obtain ⟨U', π, hconn, hfin, het, hsurj, M, hM, ⟨e⟩⟩ :=
    exists_finiteEtale_trivializing hR L hL
  exact ⟨.mk U' π hconn hfin het hsurj M hM e⟩

end WeilConjectures.CurveTrace


