-- Prove2me | Definitions.hex_b3.hex_4f.Def_SourceProof_0e72677d0cde4843d2e9c8b9
-- name    : SourceProof_0e72677d0cde4843d2e9c8b9
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:14.492269+00:00
-- url     : https://prove2.me/theorems/b34fa617-6325-5358-9059-9e6485d3a82b
-- title:
--   Source proof: sum
-- statement:
--   This module preserves the source proof of sum in the Compact System development.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Compactness/CompactSystem.lean#L273-L291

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


protected theorem _root_.Prove2MeSourceProof.h_0e72677d0cde4843d2e9c8b9 {β : Type*} {T : Set (Set β)}
    (hS : IsCompactSystem S) (hT : IsCompactSystem T) :
    IsCompactSystem {u | Sum.inl ⁻¹' u ∈ S ∧ Sum.inr ⁻¹' u ∈ T} := by
  intro u hu h_empty
  -- the parts of `u n` in `α` and in `β` have finite subintersections that are empty
  obtain ⟨n, hn⟩ := hS (fun k ↦ Sum.inl ⁻¹' u k) (fun k ↦ (hu k).1)
    (by rw [← preimage_iInter, h_empty, preimage_empty])
  obtain ⟨m, hm⟩ := hT (fun k ↦ Sum.inr ⁻¹' u k) (fun k ↦ (hu k).2)
    (by rw [← preimage_iInter, h_empty, preimage_empty])
  refine ⟨max n m, eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro (x | x) hx <;> simp only [mem_dissipate] at hx
  · refine eq_empty_iff_forall_notMem.mp hn x ?_
    simp only [mem_dissipate, mem_preimage]
    exact fun i hi ↦ hx i (hi.trans (le_max_left _ _))
  · refine eq_empty_iff_forall_notMem.mp hm x ?_
    simp only [mem_dissipate, mem_preimage]
    exact fun i hi ↦ hx i (hi.trans (le_max_right _ _))
variable {ι : Type*} {α : ι → Type*}

end IsCompactSystem
end CompactSystemBackport

variable {𝓧 𝓨 𝓚 𝓚' ι : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)} {s t : Set 𝓧} {f : ℕ → Set 𝓧}

/-! ### Auxiliary lemmas about sets and pavings -/

section Aux

variable {α : Type*} {S : Set (Set α)}

end Aux

namespace MeasureTheory

end MeasureTheory


