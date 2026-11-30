-- Prove2me | Definitions.hex_c9.hex_5e.Def_SourceProof_a8714ff7ba93a82e57df582e
-- name    : SourceProof_a8714ff7ba93a82e57df582e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:28:05.014797+00:00
-- url     : https://prove2.me/theorems/c95ec8b2-1543-59f7-b7a7-61f332c796a2
-- title:
--   Source proof: preimage prod Map mem prod Sigma Delta
-- statement:
--   This module preserves the source proof of preimage prod Map mem prod Sigma Delta in the Compact System development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/CompactSystem.lean#L258-L266

import Definitions.hex_27.hex_05.Def_SourceProof_06f81ac764b61f3855bd1072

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


theorem _root_.Prove2MeSourceProof.h_a8714ff7ba93a82e57df582e {g : 𝓨 → 𝓧} {f : 𝓚' → 𝓚} {t : Set (𝓧 × 𝓚)}
    (ht : t ∈ prodSigmaDelta p q) :
    Prod.map g f ⁻¹' t ∈ prodSigmaDelta ((g ⁻¹' ·) '' p) ((f ⁻¹' ·) '' q) := by
  obtain ⟨A, hA, K, hK, rfl⟩ := _root_.Prove2MeSourceProof.h_06f81ac764b61f3855bd1072.mp ht
  refine _root_.Prove2MeSourceProof.h_06f81ac764b61f3855bd1072.mpr ⟨fun n m ↦ g ⁻¹' A n m, fun n m ↦ ⟨A n m, hA n m, rfl⟩,
    fun n m ↦ f ⁻¹' K n m, fun n m ↦ ⟨K n m, hK n m, rfl⟩, ?_⟩
  simp [Set.preimage_iInter, Set.preimage_iUnion, Set.preimage_prod_map_prod]
end MeasureTheory


