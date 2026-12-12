-- Prove2me | solution 1 for FiniteEnergyPlane.exists_countable_subset_forall_mem_of_secondCountable
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T17:10:04.608572+00:00
-- url     : https://prove2.me/submissions/89e5d2e7-6d59-47ac-ad75-8f69e006f0e8

import Mathlib
import Mathlib.Topology.Bases
import Mathlib.Topology.Order



namespace FiniteEnergyPlane

open Topology TopologicalSpace

/-- Countable covers from a map into a second-countable space. Let `F : α → X` with `X`
second countable, `B ⊆ α`, and for each `s ∈ B` let `N s ⊆ α`. Suppose every `s ∈ B` has an open
`U ∋ F s` such that every `b ∈ B` with `F b ∈ U` lies in `N s`. Then some countable `S ⊆ B`
satisfies: every `b ∈ B` lies in `N s` for some `s ∈ S`. -/
theorem exists_countable_subset_forall_mem_of_secondCountable_aux {α X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (F : α → X) (B : Set α) (N : α → Set α)
    (hN : ∀ s ∈ B, ∃ U : Set X, IsOpen U ∧ F s ∈ U ∧ ∀ b ∈ B, F b ∈ U → b ∈ N s) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, b ∈ N s := by
  letI : TopologicalSpace α := TopologicalSpace.induced F inferInstance
  haveI := secondCountableTopology_induced α X F
  obtain ⟨S, hSB, hSc, hcov⟩ := countable_cover_nhdsWithin (f := N) (s := B) (fun s hs => by
    obtain ⟨U, hU, hsU, hUN⟩ := hN s hs
    rw [mem_nhdsWithin]
    exact ⟨F ⁻¹' U, isOpen_induced hU, hsU, fun b hb => hUN b hb.2 hb.1⟩)
  refine ⟨S, hSB, hSc, fun b hb => ?_⟩
  obtain ⟨s, hs, hbs⟩ := Set.mem_iUnion₂.1 (hcov hb)
  exact ⟨s, hs, hbs⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Topology TopologicalSpace

theorem solution {α X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (F : α → X) (B : Set α) (N : α → Set α)
    (hN : ∀ s ∈ B, ∃ U : Set X, IsOpen U ∧ F s ∈ U ∧ ∀ b ∈ B, F b ∈ U → b ∈ N s) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, b ∈ N s :=
  exists_countable_subset_forall_mem_of_secondCountable_aux F B N hN
