-- Prove2me | Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression
-- name    : FourCubesMinimum_POLY_Irreducibility_HilbertProgression
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:28:16.299076+00:00
-- url     : https://prove2.me/theorems/a7566971-7308-529a-b203-59584d9219d4
-- title:
--   Properties on integer arithmetic progressions
-- statement:
--   For a property P of integer r-tuples, defines holding on an arithmetic progression (a positive modulus and residue vector on which P holds everywhere) and holding on subprogressions (each arithmetic progression contains one on which P holds). Adapted from Tau Ceti, Bastiaan J Braams, Apache-2.0; original attribution is retained in the source.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertProgression.lean

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Properties of integer points holding on arithmetic progressions

A property `P` of points of `ℤ^r` *holds on a progression* if it holds at every `t ≡ b (mod a)`
for some `a ≥ 1` and `b ∈ ℤ^r`, and *holds on subprogressions* if every arithmetic progression
contains one on which it holds. The second notion is stable under finite conjunctions, which is
how the conditions in Hilbert's irreducibility theorem are combined.

## Main definitions

* `POLY.HoldsOnProgression P`: `P` holds on an arithmetic progression.
* `POLY.HoldsOnSubprogressions P`: every arithmetic progression contains one on which `P` holds.

## Main results

* `POLY.holdsOnSubprogressions_forall_mem`: finitely many properties holding on
  subprogressions hold together on subprogressions.
* `POLY.holdsOnSubprogressions_of_forall`: a property whose pullbacks along all affine maps
  `t ↦ b + a t` hold on progressions holds on subprogressions.
-/


namespace POLY

section Progression

variable {r : ℕ}

/-- The property `P` of points of `ℤ^r` holds on a whole arithmetic progression: there are
`a ≥ 1` and `b ∈ ℤ^r` with `P t` for every `t ≡ b (mod a)`. -/
@[expose] def HoldsOnProgression (P : (Fin r → ℤ) → Prop) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ ∃ b : Fin r → ℤ, ∀ t : Fin r → ℤ, (∀ i, t i ≡ b i [ZMOD a]) → P t

/-- Every arithmetic progression `t ≡ b (mod a)` in `ℤ^r` contains an arithmetic progression
`t ≡ b' (mod a')`, with `a ∣ a'` and `b' ≡ b (mod a)`, on which the property `P` holds. -/
@[expose] def HoldsOnSubprogressions (P : (Fin r → ℤ) → Prop) : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ b : Fin r → ℤ, ∃ a' : ℕ, 1 ≤ a' ∧ a ∣ a' ∧ ∃ b' : Fin r → ℤ,
    (∀ i, b' i ≡ b i [ZMOD a]) ∧ ∀ t : Fin r → ℤ, (∀ i, t i ≡ b' i [ZMOD a']) → P t













end Progression

end POLY


