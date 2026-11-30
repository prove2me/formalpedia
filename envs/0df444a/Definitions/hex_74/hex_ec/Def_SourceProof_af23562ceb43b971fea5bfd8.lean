-- Prove2me | Definitions.hex_74.hex_ec.Def_SourceProof_af23562ceb43b971fea5bfd8
-- name    : SourceProof_af23562ceb43b971fea5bfd8
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:56:20.57715+00:00
-- url     : https://prove2.me/theorems/74ec90a7-9c7c-5e93-ac63-325e8e3e2c1b
-- title:
--   Source proof: image
-- statement:
--   This module preserves the source proof of image in the Compact System development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/CompactSystem.lean#L165-L182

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

namespace IsCompactSystem

theorem _root_.Prove2MeSourceProof.h_af23562ceb43b971fea5bfd8 {α β : Type*} {f : α → β} {S : Set (Set α)} (hS : IsCompactSystem S)
    (hf : ∀ K ∈ S, f ⁻¹' (f '' K) = K) :
    IsCompactSystem ((f '' ·) '' S) := by
  intro C hC h_empty
  choose K hK hKC using hC
  obtain rfl : C = fun i ↦ f '' K i := funext fun i ↦ (hKC i).symm
  have h_eq : ⋂ i, K i = f ⁻¹' ⋂ i, f '' K i := by
    rw [Set.preimage_iInter]
    exact Set.iInter_congr fun i ↦ (hf _ (hK i)).symm
  obtain ⟨n, hn⟩ := hS K hK (by rw [h_eq, h_empty, Set.preimage_empty])
  refine ⟨n, Set.eq_empty_of_forall_notMem fun y hy ↦ ?_⟩
  obtain ⟨k, -, rfl⟩ := Set.mem_dissipate.mp hy 0 (Nat.zero_le n)
  have hk : k ∈ Set.dissipate K n := Set.mem_dissipate.mpr fun i hi ↦ by
    rw [← hf _ (hK i)]
    exact Set.mem_dissipate.mp hy i hi
  simp [hn] at hk
end IsCompactSystem

namespace MeasureTheory

end MeasureTheory


