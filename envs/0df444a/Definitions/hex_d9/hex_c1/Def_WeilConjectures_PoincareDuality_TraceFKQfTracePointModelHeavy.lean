-- Prove2me | Definitions.hex_d9.hex_c1.Def_WeilConjectures_PoincareDuality_TraceFKQfTracePointModelHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKQfTracePointModelHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:37:42.279909+00:00
-- url     : https://prove2.me/theorems/d9c17851-77e6-512b-9b85-2b551f51c19e
-- title:
--   R⁰ of an open and closed finite model
-- statement:
--   `openFiniteModelHigherZeroIso`: for $j$ open and closed and $p$ finite, $R^0p_*j_!\cong(j\circ p)_*$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # R⁰ of an open and closed finite model -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- `R⁰p_* j_!` is `(j ≫ p)_*` for an open and closed `j`. -/
def openFiniteModelHigherZeroIso {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j] [IsFinite p] :
    higher (openFiniteModel j p) 0 ≅ smallEtalePushforward (j ≫ p) :=
  Functor.isoWhiskerLeft (shriek j) (higherDirectImageZeroIso p) ≪≫
    Functor.isoWhiskerRight (ShriekFin.clopenIso j) (smallEtalePushforward p) ≪≫
    smallEtalePushforwardComp j p

end WeilConjectures.PoincareDuality.TraceFK


