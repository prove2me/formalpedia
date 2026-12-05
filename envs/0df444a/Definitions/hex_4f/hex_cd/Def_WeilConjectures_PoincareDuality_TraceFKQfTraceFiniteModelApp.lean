-- Prove2me | Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
-- name    : WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:33:16.620151+00:00
-- url     : https://prove2.me/theorems/4fcd33b8-4ef9-5067-a664-ccb8594d92c9
-- title:
--   The open finite model
-- statement:
--   `openFiniteModel j p`: the model $U\xrightarrow{j}P\xrightarrow{p}Y$ of $j\circ p$, for $p$ finite.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The open finite model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The model `U ⟶ P ⟶ Y` of `j ≫ p` for `p` finite. -/
abbrev openFiniteModel {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) [IsFinite p] : Model (j ≫ p) :=
  ⟨P, j, p, rfl⟩


end WeilConjectures.PoincareDuality.TraceFK


