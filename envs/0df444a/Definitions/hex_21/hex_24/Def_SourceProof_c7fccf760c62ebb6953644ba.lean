-- Prove2me | Definitions.hex_21.hex_24.Def_SourceProof_c7fccf760c62ebb6953644ba
-- name    : SourceProof_c7fccf760c62ebb6953644ba
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:08.721132+00:00
-- url     : https://prove2.me/theorems/2124751f-e4e6-43c7-9870-c24fc298d541
-- title:
--   Source proof: exists is Open ord Connected mem subset
-- statement:
--   This module preserves the source proof of exists is Open ord Connected mem subset in the Separable development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Order/Separable.lean#L41-L53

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


theorem _root_.Prove2MeSourceProof.h_c7fccf760c62ebb6953644ba {U : Set α} (hU : IsOpen U) {x : α} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ V.OrdConnected ∧ x ∈ V ∧ V ⊆ U := by
  refine ⟨interior (ordConnectedComponent U x), isOpen_interior, ⟨fun y hy z hz w hw ↦ ?_⟩,
    mem_interior_iff_mem_nhds.2 (ordConnectedComponent_mem_nhds.2 (hU.mem_nhds hx)),
    interior_subset.trans ordConnectedComponent_subset⟩
  rcases hw.1.eq_or_lt with rfl | hyw
  · exact hy
  rcases hw.2.eq_or_lt with rfl | hwz
  · exact hz
  exact mem_interior.2 ⟨Ioo y z, fun v hv ↦ OrdConnected.out inferInstance
    (interior_subset hy) (interior_subset hz) ⟨hv.1.le, hv.2.le⟩, isOpen_Ioo, hyw, hwz⟩
end OrdConnected

section Separable

end Separable


