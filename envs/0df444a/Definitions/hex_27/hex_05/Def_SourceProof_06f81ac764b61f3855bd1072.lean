-- Prove2me | Definitions.hex_27.hex_05.Def_SourceProof_06f81ac764b61f3855bd1072
-- name    : SourceProof_06f81ac764b61f3855bd1072
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:14:17.155473+00:00
-- url     : https://prove2.me/theorems/2705a572-c19c-441a-ba5d-3340685ab5e7
-- title:
--   Source proof: mem prod Sigma Delta iff
-- statement:
--   This module preserves the source proof of mem prod Sigma Delta iff in the Compact System development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/CompactSystem.lean#L235-L244

import Definitions.hex_d3.hex_c9.Def_BrownianMotion_Choquet_CompactSystem_F000
import Definitions.hex_6a.hex_24.Def_SourceProof_005d57f40e64ad0e2e5653b8

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pavings and compact systems

A paving of a type `𝓧` is a set of sets of `𝓧`, `p : Set (Set 𝓧)`. This file gathers the facts
about pavings and compact systems (`IsCompactSystem`, from Mathlib) that are needed to define
analytic sets with respect to a paving and to prove Choquet's capacitability theorem.

## Main definitions

* `MeasureTheory.prodSigmaDelta p q`: the countable intersections of countable unions of products
  `A ×ˢ K` with `A ∈ p` and `K ∈ q`.

## Main statements

* `isCompactSystem_finite`: the finite sets form a compact system.
* `IsCompactSystem.univ_sigma`: compact systems on the fibers of a sigma type over a finite index
  type give a compact system on the sigma type.
* `IsCompactSystem.image`: the image of a compact system by a map `f` is a compact system if its
  sets are saturated for `f`.
* `IsCompactSystem.fst_image_iInter`: if `q` is a compact system, the projection on the first
  coordinate commutes with the intersection of a decreasing sequence of finite unions of products
  `A ×ˢ K` with `K ∈ q`.

## Implementation notes

We use `IsCompactSystem`, which corresponds to the semi-compact pavings of Dellacherie and Meyer,
rather than compact pavings (the same notion with arbitrary intersections instead of countable
ones): this is sufficient for our applications and easier to work with.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

-- Backported source declarations from Mathlib at 6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b.
-- Mathlib is distributed under Apache-2.0; original source retained separately.
section CompactSystemBackport
open Set
namespace IsCompactSystem
variable {α : Type*} {S : Set (Set α)}

variable {ι : Type*} {α : ι → Type*}

end IsCompactSystem
end CompactSystemBackport

variable {𝓧 𝓨 𝓚 𝓚' ι : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)} {s t : Set 𝓧} {f : ℕ → Set 𝓧}

/-! ### Auxiliary lemmas about sets and pavings -/

section Aux

variable {α : Type*} {S : Set (Set α)}

end Aux

namespace MeasureTheory

theorem _root_.Prove2MeSourceProof.h_06f81ac764b61f3855bd1072 {s : Set (𝓧 × 𝓚)} :
    s ∈ prodSigmaDelta p q ↔
      ∃ A : ℕ → ℕ → Set 𝓧, (∀ n m, A n m ∈ p) ∧ ∃ K : ℕ → ℕ → Set 𝓚, (∀ n m, K n m ∈ q) ∧
        ⋂ n, ⋃ m, A n m ×ˢ K n m = s := by
  simp only [MeasureTheory.prodSigmaDelta, mem_countableInfClosure_iff_iInf,
    _root_.Prove2MeSourceProof.h_005d57f40e64ad0e2e5653b8, Set.iInf_eq_iInter]
  refine ⟨fun ⟨B, hB, hs⟩ ↦ ?_, fun ⟨A, hA, K, hK, hs⟩ ↦
    ⟨fun n ↦ ⋃ m, A n m ×ˢ K n m, fun n ↦ ⟨A n, hA n, K n, hK n, rfl⟩, hs⟩⟩
  choose A hA K hK hB_eq using hB
  exact ⟨A, hA, K, hK, by simp_rw [hB_eq]; exact hs⟩
end MeasureTheory


