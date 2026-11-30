-- Prove2me | Definitions.hex_4d.hex_09.Def_SourceProof_bada25315c56e3af552daab0
-- name    : SourceProof_bada25315c56e3af552daab0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:44:03.56995+00:00
-- url     : https://prove2.me/theorems/4d09216e-4ada-5f17-9dc9-7f681f360452
-- title:
--   Source proof: borel eq i Sup comap eval
-- statement:
--   This module preserves the source proof of borel eq i Sup comap eval in the Continuous Map development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean#L73-L145

import Definitions.hex_e1.hex_19.Def_SourceProof_a548925f8328dea79964ce60
import Definitions.hex_42.hex_4d.Def_SourceProof_b660c6b403fc89938c3788b5
import Definitions.hex_18.hex_73.Def_SourceProof_c4bc685aba1b7980115d6b2e
import Definitions.hex_56.hex_2b.Def_SourceProof_e7371a330cb1cf7326cfff61
import Definitions.hex_42.hex_0e.Def_SourceProof_f9c433817b01f3c1c370c16f
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Rémy Degenne
-/

/-!
# A measurable space structure on the type of continuous maps

In this file we endow the type `C(X, Y)` of continuous maps from `X` to `Y` with the Borel
sigma-algebra coming from the compact-open topology. We show that, under some assumptions on
`X` and `Y`, this is equal to the restriction of the product sigma-algebra over `X → Y`. This
means that a function `g : Z → C(X, Y)` is measurable if and only if, for all `x : X`,
`z ↦ g z x` is measurable. We then use this to build a measurable equivalence between
`{f : X → Y // Continuous f}` and `C(X, Y)`.

## Main definition

* `MeasurableEquiv.continuousMapToFun X Y`: A measurable equivalence between
  `C(X, Y)` and `{f : X → Y // Continuous f}`.

## Main statements

* `borel_eq_iSup_comap_eval`: The sigma-algebra over `C(X, Y)` is the coarsest that makes
  the maps `f ↦ f x` measurable for all `x : X`.
* `measurable_iff_eval`: A function `g : Z → C(X, Y)` is measurable if and only if,
  for all `x : X`, `z ↦ g z x` is measurable.

## References

* <https://math.stackexchange.com/questions/4789531/when-does-the-borel-sigma-algebra-of-compact-convergence-coincide-with-the-pr>

## Tags

continuous map, sigma-algebra
-/

@[expose] public section

section P2MDirectedCover
open Set
variable {X : Type*} [TopologicalSpace X] {s : Set X}

end P2MDirectedCover

namespace TopologicalSpace
section P2MContinuousMapHelpers
open Set
variable {α : Type*} [TopologicalSpace α] {B : Set (Set α)}

end P2MContinuousMapHelpers
end TopologicalSpace

open MeasurableSpace TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable [SecondCountableTopology X] [SecondCountableTopology Y]
  [LocallyCompactSpace X] [RegularSpace Y]

namespace ContinuousMap


theorem _root_.Prove2MeSourceProof.h_bada25315c56e3af552daab0 :
    borel C(X, Y) = ⨆ x : X, (borel Y).comap fun f ↦ f x := by
  refine le_antisymm ?_ _root_.Prove2MeSourceProof.h_a548925f8328dea79964ce60
  -- Denote `M(K, U)` the set of functions `f` such that `Set.MapsTo f K U`. These form a
  -- basis for the compact-open topology when `K` is compact and `U` is open.
  -- Because `C(X, Y)` is second-countable, it suffices to prove that those sets are measurable
  -- for the coarsest sigma-algebra that makes the maps `f ↦ f x` measurable for all `x : X`.
  -- Let therefore `K` be a compact set of `X` and `U` an open set of `Y`.
  rw [borel_eq_generateFrom_of_subbasis compactOpen_eq]
  apply generateFrom_le
  rintro - ⟨K, hK, U, hU, rfl⟩
  obtain rfl | ⟨x, hx⟩ := U.eq_empty_or_nonempty
  · simp
  -- Consider `V` a countable basis of the topology on `Y` obtained by taking the finite unions
  -- of sets of `countableBasis Y`.
  let V := Set.sUnion '' {f : Set (Set Y) | f.Finite ∧ f ⊆ countableBasis Y}
  have hV : IsTopologicalBasis V := (_root_.Prove2MeSourceProof.h_b660c6b403fc89938c3788b5 (hB := (isBasis_countableBasis Y)))
  have cV : V.Countable :=
    (Set.countable_ofPred_finite_subset (countable_countableBasis Y)).image _
  -- Because `Y` is regular, we have `U = ⋃_{v ∈ V, closure v ⊆ U} v`.
  -- For any continuous `f` such that `f '' K ⊆ U`, because `K` is compact, `f '' K` is compact.
  -- Because the set `{v ∈ V, closure v ⊆ U}` is a directed set of open sets that covers `f '' K`,
  -- we deduce that there exists `v ∈ V` such that `f '' K ⊆ closure v`.
  have (f : C(X, Y)) (hf : K.MapsTo f U) : ∃ v ∈ V, closure v ⊆ U ∧ K.MapsTo f (closure v) := by
    simp_rw [Set.mapsTo_iff_image_subset] at hf ⊢
    rw [(_root_.Prove2MeSourceProof.h_c4bc685aba1b7980115d6b2e (hB := hV)) hU] at hf
    obtain ⟨b, ⟨hb1, hb2⟩, hb3⟩ : ∃ b, (b ∈ V ∧ closure b ⊆ U) ∧ f '' K ⊆ b := by
      refine (_root_.Prove2MeSourceProof.h_e7371a330cb1cf7326cfff61 (hs := (hK.image f.continuous))) _ ?_ hf ?_ ?_
      · exact fun v hv ↦ hV.isOpen hv.1
      · rintro - ⟨⟨f, ⟨hf1, hf2⟩, rfl⟩, hf3⟩ - ⟨⟨g, ⟨hg1, hg2⟩, rfl⟩, hg3⟩
        exact ⟨⋃₀ (f ∪ g), ⟨⟨f ∪ g, ⟨hf1.union hg1, by grind⟩, rfl⟩,
          by simp_all [Set.sUnion_union]⟩, by grind, by grind⟩
      · obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := hV.nhds_basis_closure x |>.mem_iff.1 <| hU.mem_nhds hx
        exact ⟨v, hv2, hv3⟩
    exact ⟨b, hb1, hb2, hb3.trans subset_closure⟩
  -- Therefore, we obtain that
  -- `M(K, U) = ⋃_{u ∈ V, closure u ⊆ U}, M(K, closure u)`.
  have : {f : C(X, Y) | K.MapsTo f U} =
      ⋃ u ∈ V, ⋃ (_ : closure u ⊆ U), {f : C(X, Y) | K.MapsTo f (closure u)} := by
    ext f
    simpa using ⟨by grind, fun ⟨u, hu1, hu2, hu3⟩ ↦ hu3.mono_right hu1⟩
  simp_rw [this]
  -- In particular, because `V` is countable, this is a countable union.
  -- To show measurability it is therefore enough to show the measurability of each term.
  refine .biUnion cV (fun v hv1 ↦ .iUnion (fun hv2 ↦ ?_))
  -- Consider now `v ∈ V` such that `closure v ⊆ U`.
  -- Consider `Q` a countable dense subset of `K`, which exists by second-countability assumption.
  obtain ⟨Q, cQ, hQ, dQ⟩ := _root_.Prove2MeSourceProof.h_f9c433817b01f3c1c370c16f K
  -- Because `f` is continuous and `closure v` is closed and `Q` is dense in `K`, having
  -- `f '' K ⊆ closure v` is the same as `f '' Q ⊆ closure v`.
  have : {f : C(X, Y) | K.MapsTo f (closure v)} = {f : C(X, Y) | Q.MapsTo f (closure v)} := by
    ext f
    refine ⟨fun h ↦ h.mono_left hQ, fun h ↦ ?_⟩
    simpa using h.closure f.continuous |>.mono_left dQ
  -- We can write `M(Q, closure v) = ⋂ q ∈ Q, (fun f ↦ f q) ⁻¹' (closure v)`.
  have : {f : C(X, Y) | K.MapsTo f (closure v)} = ⋂ q ∈ Q, (fun f ↦ f q) ⁻¹' (closure v) := by
    ext f
    rw [this, Set.mem_iInter₂]
    exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩
  rw [this]
  -- This is a countable intersection, so it suffices to prove that each term is measurable.
  -- Because `closure v` is closed, it is measurable, so it suffices to prove that
  -- for any `q ∈ Q`, `fun f ↦ f q` is measurable for the product σ-algebra.
  -- The latter is the coarsest σ-algebra which makes the maps `fun f ↦ f x` measurable,
  -- so we are done.
  borelize Y
  refine .biInter cQ fun q hq ↦ .preimage measurableSet_closure (.le (le_iSup _ q) ?_)
  rw [BorelSpace.measurable_eq (α := Y)]
  exact comap_measurable _
variable [mY : MeasurableSpace Y] [BorelSpace Y]

end ContinuousMap

namespace MeasurableEquiv

variable [MeasurableSpace Y] [BorelSpace Y]

end MeasurableEquiv


