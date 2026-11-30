-- Prove2me | Definitions.hex_7c.hex_f5.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F000
-- name    : BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:56:21.791724+00:00
-- url     : https://prove2.me/theorems/7cf5afbf-66ad-573f-af9d-4ee75a099cc5
-- title:
--   BrownianMotion definitions: Separable
-- statement:
--   This module preserves the definitions and supporting declarations in the Separable development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Order/Separable.lean#L72-L84

import Mathlib.Topology.Order.T5

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-!
# Hereditary separability of linear orders

In this file we prove some results about a separable linearly ordered topological space.

## Main results

* `exists_isOpen_ordConnected_mem_subset`: every point of an open set has an open order connected
  neighbourhood contained in that set.
* `isTopologicalBasis_isOpen_ordConnected`: the open order connected sets form a topological basis.
* `countable_ofPred_isolated_subtype`: in a separable linearly ordered topological space, the
  points of a subset that are isolated in the subspace topology form a countable set.
* `countable_ofPred_isolated_within`: the same statement for the points `x ∈ s` with
  `𝓝[s \ {x}] x = ⊥`, as a set in `α`.
* `Set.separableSpace`: a separable linearly ordered topological space is hereditarily separable.

## TODO

Define the class of GO-spaces and generalize the hereditary separability result.

-/

public section

open Filter Set TopologicalSpace
open scoped Topology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

section OrdConnected

end OrdConnected

section Separable

private lemma countable_isolated_inter_Ioi_aux [SeparableSpace α] {s : Set α} {W : s → Set α}
    (hWo : ∀ x, IsOpen {x} → IsOpen (W x)) (hWc : ∀ x, IsOpen {x} → (W x).OrdConnected)
    (hWx : ∀ x, IsOpen {x} → {x.1} = W x ∩ s) :
    {x : s | IsOpen {x} ∧ (W x ∩ Ioi x).Nonempty}.Countable := by
  refine PairwiseDisjoint.countable_of_isOpen ?_ ?_ fun _ hx ↦ hx.2
  · rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    refine disjoint_left.2 fun z hzx hzy ↦ ?_
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hxy) with h | h
    · exact h.ne' ((hWx x hx).ge
        ⟨(hWc x hx).out ((hWx x hx).le rfl).1 hzx.1 ⟨h.le, hzy.2.le⟩, y.2⟩)
    · exact h.ne' ((hWx y hy).ge
        ⟨(hWc y hy).out ((hWx y hy).le rfl).1 hzy.1 ⟨h.le, hzx.2.le⟩, x.2⟩)
  · exact fun x hx ↦ (hWo x hx.1).inter isOpen_Ioi
end Separable


