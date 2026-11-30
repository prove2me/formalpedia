-- Prove2me | Definitions.hex_8f.hex_77.Def_SourceProof_ff2c21e0380f4a8a20ab44eb
-- name    : SourceProof_ff2c21e0380f4a8a20ab44eb
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:32:26.481836+00:00
-- url     : https://prove2.me/theorems/8f77e48f-695d-4560-8f76-837d539c0fcd
-- title:
--   Source proof: sigma
-- statement:
--   This module preserves the source proof of sigma in the Compact System development.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Compactness/CompactSystem.lean#L305-L338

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


protected theorem _root_.Prove2MeSourceProof.h_ff2c21e0380f4a8a20ab44eb {C : ∀ i, Set (Set (α i))} (hC : ∀ i, IsCompactSystem (C i)) :
    IsCompactSystem {S : Set (Σ i, α i) | ∃ s : Finset ι, S ∈ (s : Set ι).sigma '' univ.pi C} := by
  classical
  intro S hS h_empty
  simp only [mem_ofPred_eq, mem_image, mem_pi, mem_univ, forall_const] at hS
  choose s x hx hxS using hS
  obtain rfl : S = fun n ↦ (s n : Set ι).sigma (x n) := funext fun n ↦ (hxS n).symm
  -- for each `i`, the fibers over `i` of the first sets have empty intersection
  have key (i : ι) : ∃ N, ∀ y, ⟨i, y⟩ ∉ dissipate (fun n ↦ (s n : Set ι).sigma (x n)) N := by
    by_cases! hi : ∀ n, i ∈ s n
    · -- `C i` is a compact system and the intersection of the fibers over `i` is empty
      obtain ⟨N, hN⟩ := hC i (fun n ↦ x n i) (fun n ↦ hx n i) <| by
        refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
        refine eq_empty_iff_forall_notMem.mp h_empty ⟨i, y⟩ ?_
        simp only [mem_iInter, mem_sigma_iff] at hy ⊢
        exact fun n ↦ ⟨hi n, hy n⟩
      refine ⟨N, fun y hy ↦ eq_empty_iff_forall_notMem.mp hN y ?_⟩
      simp only [mem_dissipate, mem_sigma_iff] at hy ⊢
      exact fun n hn ↦ (hy n hn).2
    · -- `i ∉ s n` for some `n`
      obtain ⟨n, hn⟩ := hi
      refine ⟨n, fun y hy ↦ hn ?_⟩
      simp only [mem_dissipate, mem_sigma_iff] at hy
      exact (hy n le_rfl).1
  -- only the finitely many `i ∈ s 0` matter
  choose N hN using key
  refine ⟨(s 0).sup N, eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ⟨i, y⟩ hiy
  have hi0 : i ∈ s 0 := by
    simp only [mem_dissipate, mem_sigma_iff] at hiy
    exact (hiy 0 (Nat.zero_le _)).1
  exact hN i y (antitone_dissipate (Finset.le_sup hi0) hiy)
end IsCompactSystem
end CompactSystemBackport

variable {𝓧 𝓨 𝓚 𝓚' ι : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)} {s t : Set 𝓧} {f : ℕ → Set 𝓧}

/-! ### Auxiliary lemmas about sets and pavings -/

section Aux

variable {α : Type*} {S : Set (Set α)}

end Aux

namespace MeasureTheory

end MeasureTheory


