-- Prove2me | Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace
-- name    : WeilConjectures_PoincareDuality_TraceFKQfTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:31:47.014876+00:00
-- url     : https://prove2.me/theorems/4bd8168d-51c6-5c52-a423-56b1b36b0f15
-- title:
--   Compactification models
-- statement:
--   Here a `Model f` of $f:X\to S$ is a factorization $X\xrightarrow{j}P\xrightarrow{p}S$ with $j$ an open immersion and $p$ proper, and `higher c m` $=R^mp_*\circ j_!$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_10.hex_73.Def_WeilConjectures_Etale_RfShriek
import Definitions.hex_9f.hex_70.Def_WeilConjectures_Etale_TraceFlatSupportTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactification models -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

open WeilConjectures.Etale.TraceFlat

/-- A factorization of `f` as an open immersion followed by a proper morphism. -/
structure Model {X S : Scheme.{0}} (f : X ⟶ S) where
  P : Scheme.{0}
  j : X ⟶ P
  p : P ⟶ S
  [open_j : IsOpenImmersion j]
  [proper_p : IsProper p]
  fac : j ≫ p = f

attribute [instance] Model.open_j Model.proper_p

/-- `R^m p_* ∘ j_!` for a model `c`. -/
abbrev higher {X S : Scheme.{0}} {f : X ⟶ S} (c : Model f) (m : ℕ) :=
  RfShriek.higher c.j c.p m

/-- The trivial model of a proper morphism. -/
abbrev properModel {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] : Model f :=
  ⟨X, 𝟙 X, f, Category.id_comp f⟩

end WeilConjectures.PoincareDuality.TraceFK


