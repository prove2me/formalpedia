-- Prove2me | Definitions.hex_80.hex_d6.Def_SourceProof_caf1397a997f76eccd43a681
-- name    : SourceProof_caf1397a997f76eccd43a681
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:07:00.066466+00:00
-- url     : https://prove2.me/theorems/80d6be06-6d55-4fcf-9921-05c511aed3c9
-- title:
--   Source proof: mem countable Inf Closure iff antitone
-- statement:
--   This module preserves the source proof of mem countable Inf Closure iff antitone in the Compact System development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/CompactSystem.lean#L283-L297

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


theorem _root_.Prove2MeSourceProof.h_caf1397a997f76eccd43a681 {α : Type*} [CompleteLattice α]
    {S : Set α} {a : α} (hS : InfClosed S) :
    a ∈ countableInfClosure S ↔ ∃ t : ℕ → α, (∀ n, t n ∈ S) ∧ Antitone t ∧ ⨅ n, t n = a := by
  rw [mem_countableInfClosure_iff_iInf]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ?_, fun ⟨t, ht, _, h⟩ ↦ ⟨t, ht, h⟩⟩
  -- replace `t n` by the infimum of the `t i` for `i ≤ n`
  refine ⟨fun n ↦ (Finset.Iic n).inf' Finset.nonempty_Iic t,
    fun n ↦ hS.finsetInf'_mem _ fun i _ ↦ ht i,
    fun m n hmn ↦ Finset.inf'_mono _ (Finset.Iic_subset_Iic.mpr hmn) _, ?_⟩
  rw [← h]
  exact le_antisymm
    (le_iInf fun n ↦ iInf_le_of_le n (Finset.inf'_le t (Finset.mem_Iic.mpr le_rfl)))
    (le_iInf fun n ↦ Finset.le_inf' _ _ fun i _ ↦ iInf_le _ i)
end MeasureTheory


