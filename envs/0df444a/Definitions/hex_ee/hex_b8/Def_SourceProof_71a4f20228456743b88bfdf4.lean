-- Prove2me | Definitions.hex_ee.hex_b8.Def_SourceProof_71a4f20228456743b88bfdf4
-- name    : SourceProof_71a4f20228456743b88bfdf4
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:32:04.796992+00:00
-- url     : https://prove2.me/theorems/eeb8e202-42b0-42ec-9080-a4996c241890
-- title:
--   Source proof: countable of Pred isolated subtype
-- statement:
--   This module preserves the source proof of countable of Pred isolated subtype in the Separable development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Topology/Order/Separable.lean#L86-L113

import Batteries.Tactic.OpenPrivate
import Definitions.hex_7c.hex_f5.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F000
import Definitions.hex_21.hex_24.Def_SourceProof_c7fccf760c62ebb6953644ba

open private countable_isolated_inter_Ioi_aux from Definitions.hex_7c.hex_f5.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F000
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


theorem _root_.Prove2MeSourceProof.h_71a4f20228456743b88bfdf4 [SeparableSpace α] (s : Set α) :
    {x : s | IsOpen {x}}.Countable := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense α
  -- Each such point `x` has an open order connected neighbourhood `W x` meeting `s` only in `x`.
  have key (x : s) (hx : IsOpen {x}) : ∃ W, IsOpen W ∧ W.OrdConnected ∧ {x.1} = W ∩ s := by
    obtain ⟨U, hU, hUx⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hx
    obtain ⟨W, hWo, hWc, hxW, hWU⟩ := _root_.Prove2MeSourceProof.h_c7fccf760c62ebb6953644ba hU (hUx.ge rfl)
    refine ⟨W, hWo, hWc, Subset.antisymm (fun _ h ↦ h ▸ ⟨hxW, x.2⟩) fun y hy ↦ ?_⟩
    exact congrArg Subtype.val <|
      hUx.le (show (⟨y, hy.2⟩ : s) ∈ Subtype.val ⁻¹' U from hWU hy.1)
  choose! W hWo hWc hWx using key
  -- The sets `W x ∩ Ioi x` are then pairwise disjoint, as are the sets `W x ∩ Iio x`.
  have hcr : {x : s | IsOpen {x} ∧ (W x ∩ Ioi x).Nonempty}.Countable :=
    countable_isolated_inter_Ioi_aux hWo hWc hWx
  have hcl : {x : s | IsOpen {x} ∧ (W x ∩ Iio x).Nonempty}.Countable :=
    countable_isolated_inter_Ioi_aux (α := αᵒᵈ) hWo (fun x hx ↦ (hWc x hx).dual) hWx
  -- An isolated point with nothing of `W x` on either side is isolated in `α`, hence lies in `D`.
  refine ((hcr.union hcl).union (hDc.preimage Subtype.val_injective)).mono fun x hx ↦ ?_
  rcases (W x ∩ Ioi x).eq_empty_or_nonempty with h₁ | h₁
  · rcases (W x ∩ Iio x).eq_empty_or_nonempty with h₂ | h₂
    · have hsing : W x = {x.1} := calc
        _ = W x ∩ Iio x ∪ W x ∩ {x.1} ∪ W x ∩ Ioi x := by grind
        _ = {x.1} := by grind
      have ho : IsOpen ({x.1} : Set α) := hsing ▸ hWo x hx
      obtain ⟨y, hy, hyD⟩ := mem_closure_iff.1 (hDd x.1) {x.1} ho (by simp)
      exact .inr (show x.1 ∈ D from Set.mem_singleton_iff.1 hy ▸ hyD)
    · exact .inl (.inr ⟨hx, h₂⟩)
  · exact .inl (.inl ⟨hx, h₁⟩)
end Separable


