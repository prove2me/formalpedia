-- Prove2me | Definitions.hex_9e.hex_20.Def_SourceProof_951da63eacf044eca72f1a62
-- name    : SourceProof_951da63eacf044eca72f1a62
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:48:22.92393+00:00
-- url     : https://prove2.me/theorems/9e20e831-090b-4340-a8e4-a5f5bd46b183
-- title:
--   Source proof: mem sup Closure set iff
-- statement:
--   This module preserves the source proof of mem sup Closure set iff in the Compact System development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/CompactSystem.lean#L84-L109

import Definitions.hex_be.hex_d5.Def_SourceProof_89ba2c2f8509c3c2ed4ac2cb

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

theorem _root_.Prove2MeSourceProof.h_951da63eacf044eca72f1a62 (s : Set α) :
    s ∈ supClosure S ↔ ∃ (t : Finset ℕ) (_ : t.Nonempty) (A : ℕ → Set α),
      (∀ n ∈ t, A n ∈ S) ∧ s = ⋃ n ∈ t, A n := by
  rw [_root_.Prove2MeSourceProof.h_89ba2c2f8509c3c2ed4ac2cb]
  refine ⟨fun ⟨L, hL_nonempty, hL_eq, hL_subset⟩ ↦ ?_, fun ⟨t, ht_nonempty, A, hA, h_eq⟩ ↦ ?_⟩
  · classical
    have hcard : L.toList.length = L.card := Finset.length_toList L
    refine ⟨Finset.range L.card,
      Finset.nonempty_range_iff.mpr (Finset.card_ne_zero.mpr hL_nonempty),
      fun n ↦ if h : n < L.toList.length then L.toList[n] else ∅, ?_, ?_⟩
    · intro n hn
      rw [Finset.mem_range, ← hcard] at hn
      simp only [dif_pos hn]
      exact hL_subset (Finset.mem_coe.mpr (Finset.mem_toList.mp (List.getElem_mem hn)))
    · ext x
      rw [hL_eq]
      simp only [Set.mem_sUnion, Finset.mem_coe, Set.mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨u, hu, hxu⟩
        obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hu)
        exact ⟨n, hcard ▸ hn, by simpa only [dif_pos hn]⟩
      · rintro ⟨n, hn, hxn⟩
        rw [← hcard] at hn
        rw [dif_pos hn] at hxn
        exact ⟨_, Finset.mem_toList.mp (List.getElem_mem hn), hxn⟩
  · exact ⟨t.image A, by simpa, by simpa, by simpa⟩
end Aux

namespace MeasureTheory

end MeasureTheory


