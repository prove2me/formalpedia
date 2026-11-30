-- Prove2me | Definitions.hex_06.hex_82.Def_SourceProof_40e2a3a18d0446032ea181d4
-- name    : SourceProof_40e2a3a18d0446032ea181d4
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:58:31.847442+00:00
-- url     : https://prove2.me/theorems/068278dc-b470-4a90-916a-110fc1909c57
-- title:
--   Source proof: prod
-- statement:
--   This module preserves the source proof of prod in the Compact System development.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Compactness/CompactSystem.lean#L258-L261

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


protected theorem _root_.Prove2MeSourceProof.h_40e2a3a18d0446032ea181d4 {β : Type*} {T : Set (Set β)}
    (hS : IsCompactSystem S) (hT : IsCompactSystem T) :
    IsCompactSystem (image2 (· ×ˢ ·) S T) := by
  intro u hu h_empty
  choose s hs t ht hst using hu
  obtain rfl : u = fun n ↦ s n ×ˢ t n := funext fun n ↦ (hst n).symm
  have hprod : (⋂ n, s n) ×ˢ (⋂ n, t n) = ⋂ n, s n ×ˢ t n := by
    ext ⟨a, b⟩
    simp only [mem_prod, mem_iInter]
    exact ⟨fun h n ↦ ⟨h.1 n, h.2 n⟩, fun h ↦ ⟨fun n ↦ (h n).1, fun n ↦ (h n).2⟩⟩
  have hempty : (⋂ n, s n) = ∅ ∨ (⋂ n, t n) = ∅ :=
    prod_eq_empty_iff.mp (hprod.trans h_empty)
  rcases hempty with h | h
  · obtain ⟨n, hn⟩ := hS s hs h
    refine ⟨n, eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
    exact eq_empty_iff_forall_notMem.mp hn x.1
      (mem_dissipate.mpr fun k hk ↦ (mem_dissipate.mp hx k hk).1)
  · obtain ⟨n, hn⟩ := hT t ht h
    refine ⟨n, eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
    exact eq_empty_iff_forall_notMem.mp hn x.2
      (mem_dissipate.mpr fun k hk ↦ (mem_dissipate.mp hx k hk).2)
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


