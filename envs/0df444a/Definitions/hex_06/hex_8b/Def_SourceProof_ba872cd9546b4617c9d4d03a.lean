-- Prove2me | Definitions.hex_06.hex_8b.Def_SourceProof_ba872cd9546b4617c9d4d03a
-- name    : SourceProof_ba872cd9546b4617c9d4d03a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:36:29.854793+00:00
-- url     : https://prove2.me/theorems/068bbf76-85b3-48bb-8ea3-d8725d7849b7
-- title:
--   Source proof: fst image i Inter
-- statement:
--   This module preserves the source proof of fst image i Inter in the Compact System development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/CompactSystem.lean#L311-L334

import Definitions.hex_71.hex_21.Def_SourceProof_4a4601fd7544ffb7c609a651
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact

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


theorem _root_.Prove2MeSourceProof.h_ba872cd9546b4617c9d4d03a (hq : IsCompactSystem q)
    {B : ℕ → Set (𝓧 × 𝓚)} (hB_anti : Antitone B)
    (hB : ∀ n, B n ∈ supClosure (Set.image2 (· ×ˢ ·) p q)) :
    Prod.fst '' (⋂ n, B n) = ⋂ n, Prod.fst '' B n := by
  refine subset_antisymm (Set.image_iInter_subset _ _) fun x hx ↦ ?_
  -- the fibers of the sets `B n` over `x` are finite unions of sets of `insert ∅ q`
  have h_fiber n : {k | (x, k) ∈ B n} ∈ supClosure (insert ∅ q) := by
    refine supClosure_min (t := {t | {k | (x, k) ∈ t} ∈ supClosure (insert ∅ q)}) ?_
      (fun t ht t' ht' ↦ by
        change {k | (x, k) ∈ t ∪ t'} ∈ supClosure (insert ∅ q)
        rw [show {k | (x, k) ∈ t ∪ t'} =
          {k | (x, k) ∈ t} ∪ {k | (x, k) ∈ t'} from rfl]
        exact supClosed_supClosure ht ht') (hB n)
    rintro _ ⟨A, -, K, hK, rfl⟩
    refine subset_supClosure ?_
    by_cases hxA : x ∈ A
    · exact Set.mem_insert_of_mem _ (by simpa [hxA] using hK)
    · exact Or.inl (by simp [hxA])
  -- the fibers are nonempty and decreasing, and `supClosure (insert ∅ q)` is a compact system
  have h_nonempty n : (Set.dissipate (fun n ↦ {k | (x, k) ∈ B n}) n).Nonempty := by
    obtain ⟨⟨x', k⟩, hk, rfl⟩ := Set.mem_iInter.mp hx n
    exact ⟨k, Set.mem_dissipate.mpr fun i hi ↦ hB_anti hi hk⟩
  obtain ⟨k, hk⟩ := (_root_.Prove2MeSourceProof.h_4a4601fd7544ffb7c609a651 (hS := hq.insert_empty)).nonempty_iInter h_fiber h_nonempty
  exact ⟨(x, k), Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mp hk n, rfl⟩
end MeasureTheory


