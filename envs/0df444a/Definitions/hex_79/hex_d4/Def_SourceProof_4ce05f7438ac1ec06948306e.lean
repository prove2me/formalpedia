-- Prove2me | Definitions.hex_79.hex_d4.Def_SourceProof_4ce05f7438ac1ec06948306e
-- name    : SourceProof_4ce05f7438ac1ec06948306e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:22:32.906181+00:00
-- url     : https://prove2.me/theorems/79d41327-a0c0-4f14-8a93-3cd4386dd554
-- title:
--   Source proof: countable Inf Closure
-- statement:
--   This module preserves the source proof of countable Inf Closure in the Compact System development.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Compactness/CompactSystem.lean#L240-L243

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


protected theorem _root_.Prove2MeSourceProof.h_4ce05f7438ac1ec06948306e (hS : IsCompactSystem S) :
    IsCompactSystem (countableInfClosure S) := by
  intro D hD hD_empty
  simp only [mem_countableInfClosure_iff_iInf, iInf_eq_iInter] at hD
  choose t ht hDt using hD
  obtain rfl : D = fun i ↦ ⋂ n, t i n := funext fun i ↦ (hDt i).symm
  obtain ⟨n, hn⟩ := hS (fun k ↦ t k.unpair.1 k.unpair.2) (fun k ↦ ht _ _)
    (by rwa [iInter_unpair])
  refine ⟨n, subset_eq_empty (fun x hx ↦ ?_) hn⟩
  simp only [mem_dissipate, mem_iInter] at hx ⊢
  exact fun k hk ↦ hx _ ((Nat.unpair_left_le k).trans hk) _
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


