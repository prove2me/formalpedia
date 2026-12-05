-- Prove2me | Definitions.hex_87.hex_2a.Def_WeilConjectures_Etale_OpenFiniteModelZeroIsoHeavy
-- name    : WeilConjectures_Etale_OpenFiniteModelZeroIsoHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:11:30.01435+00:00
-- url     : https://prove2.me/theorems/872a5092-231e-55a8-8d3a-6890533f896f
-- title:
--   $R^0(j,p)_!\cong(pj)_*$ for an open and closed $j$ and a finite $p$
-- statement:
--   For $j$ open and closed and $p$ finite, `openFiniteModelZeroIso j p n hn` is the isomorphism $R^n(j,p)_!\cong(pj)_*$ for $n=0$ (given by `hn`).\n\n**Formalization Note.** The identification $\theta:R^0(j,p)_!\cong(pj)_*$ for a model whose open part is also closed is written `openFiniteModelZeroIso j p n hn` (with $n=0$ given by `hn`), i.e. the library isomorphism `openFiniteModelHigherZeroIso j p` precomposed with an explicit `eqToIso` so that its source is literally `RfShriek.higher j p n`. This changes only the presentation (the kernel checks the statement much faster), not the mathematical content.
--
--   **Formalization Note.** This bundle holds only this isomorphism; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_c1.Def_WeilConjectures_PoincareDuality_TraceFKQfTracePointModelHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $R^0(j,p)_!\cong(pj)_*$ for an open and closed $j$ and a finite $p$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The isomorphism `RfShriek.higher j p n ≅ (j ≫ p)_*` for `n = 0`, `j` open and closed and `p` finite. -/
def openFiniteModelZeroIso {U P Y : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j]
    [IsFinite p] (n : ℕ) (hn : n = 0) : RfShriek.higher j p n ≅ smallEtalePushforward (j ≫ p) :=
  eqToIso (by subst hn; rfl) ≪≫ openFiniteModelHigherZeroIso j p

end WeilConjectures.Etale


