-- Prove2me | Definitions.hex_fa.hex_67.Def_WeilConjectures_TraceFormula_FinitenessStratMain
-- name    : WeilConjectures_TraceFormula_FinitenessStratMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:52.588124+00:00
-- url     : https://prove2.me/theorems/fa675875-7438-5ba4-81d4-597521c6b380
-- title:
--   Finite radicial extensions
-- statement:
--   `IsFiniteRadicialExt R B q`: $B$ is finite over $R$, $R\to B$ is injective, and every element of $B$ has a $q^n$-th power in $R$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_34.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratClosed
import Definitions.hex_45.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessStratSep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite radicial extensions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.ProjLine WeilConjectures.Etale



set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ULift.algebra'

/-- `B` is finite over `R`, `R → B` is injective, and every element of `B` has a `q^n`-th power in `R`. -/
def IsFiniteRadicialExt (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] (q : ℕ) : Prop :=
  Module.Finite R B ∧ Function.Injective (algebraMap R B) ∧
    ∀ b : B, ∃ n : ℕ, b ^ q ^ n ∈ (algebraMap R B).range

end WeilConjectures.TraceFormula.Finiteness


