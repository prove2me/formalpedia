-- Prove2me | Definitions.hex_61.hex_b0.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F001
-- name    : BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:48:21.638507+00:00
-- url     : https://prove2.me/theorems/61b0a06e-72f2-5270-b52d-2aeda92f1a77
-- title:
--   BrownianMotion definitions: Separable
-- statement:
--   This module preserves the definitions and supporting declarations in the Separable development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Order/Separable.lean#L125-L157

import Definitions.hex_ee.hex_b8.Def_SourceProof_71a4f20228456743b88bfdf4
import Definitions.hex_21.hex_24.Def_SourceProof_c7fccf760c62ebb6953644ba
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

/-- A separable linearly ordered topological space is hereditarily separable: every subset,
equipped with the subspace topology, is a separable space. -/
instance Set.separableSpace [SeparableSpace α] (s : Set α) : SeparableSpace s := by
  obtain ⟨D, hc, hd⟩ := exists_countable_dense α
  -- A point of `s` strictly between `p` and `q`, whenever there is one.
  have hchoice (p q) : ∃ z : α, (s ∩ Ioo p q).Nonempty → z ∈ s ∩ Ioo p q := by
    by_cases h : (s ∩ Ioo p q).Nonempty
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨p, fun h' ↦ absurd h' h⟩
  choose a ha using hchoice
  refine ⟨⟨{x : s | IsOpen {x}} ∪ Subtype.val ⁻¹' image2 a D D,
    (_root_.Prove2MeSourceProof.h_71a4f20228456743b88bfdf4 s).union
    ((hc.image2 hc a).preimage Subtype.val_injective), ?_⟩⟩
  refine dense_iff_inter_open.2 fun O hO ⟨x, hxO⟩ ↦ ?_
  by_cases hxiso : IsOpen {x}
  · exact ⟨x, hxO, .inl hxiso⟩
  obtain ⟨U, hU, hUO⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hO
  obtain ⟨W, hWo, hWc, hWx, hWU⟩ := _root_.Prove2MeSourceProof.h_c7fccf760c62ebb6953644ba hU (hUO.ge hxO)
  -- A point `b` of `s` in `W` with points of `W` strictly on either side of it.
  obtain ⟨b, hbs, hlo, hhi⟩ :
      ∃ b ∈ s, (W ∩ Iio b).Nonempty ∧ (W ∩ Ioi b).Nonempty := by
    rw [isOpen_singleton_iff_punctured_nhds] at hxiso
    have : NeBot (𝓝[≠] x) := ⟨hxiso⟩
    have hWinf : (Subtype.val ⁻¹' W).Infinite :=
      infinite_of_mem_nhds x ((hWo.preimage continuous_subtype_val).mem_nhds hWx)
    by_contra! h
    exact hWinf (finite_of_forall_not_lt_lt fun a ha b hb c hc hab hbc ↦
      (h b b.2 ⟨a, ha, hab⟩).subset ⟨hc, hbc⟩)
  obtain ⟨p, hpD, hpW⟩ := hd.exists_mem_open (hWo.inter isOpen_Iio) hlo
  obtain ⟨q, hqD, hqW⟩ := hd.exists_mem_open (hWo.inter isOpen_Ioi) hhi
  obtain ⟨hasq, hapq⟩ := ha p q ⟨b, hbs, hpW.2, hqW.2⟩
  exact ⟨⟨a p q, hasq⟩, hUO.le (hWU (hWc.out hpW.1 hqW.1 (Ioo_subset_Icc_self hapq))),
    .inr ⟨p, hpD, q, hqD, rfl⟩⟩
end Separable


