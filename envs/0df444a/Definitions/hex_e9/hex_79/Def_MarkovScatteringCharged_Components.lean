-- Prove2me | Definitions.hex_e9.hex_79.Def_MarkovScatteringCharged_Components
-- name    : MarkovScatteringCharged_Components
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:17.274376+00:00
-- url     : https://prove2.me/theorems/e979a4fe-3693-4d21-ad52-3dc893653b61
-- title:
--   Shared-site coefficient context · Components
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/Components.lean

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Union

namespace MarkovScattering

variable {V : Type*}

/-- Two vertex sets are separated if they are disjoint and have no edges between them. -/
def Separated (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

private noncomputable def componentAt (G : SimpleGraph V) (S : Finset V)
    (u : {v // v ∈ S}) : Finset V := by
  classical
  exact (S.attach.filter fun v => (G.induce (↑S : Set V)).Reachable u v).map
    ⟨Subtype.val, Subtype.val_injective⟩

private theorem mem_componentAt {G : SimpleGraph V} {S : Finset V}
    {u : {v // v ∈ S}} {v : V} :
    v ∈ componentAt G S u ↔ ∃ hv : v ∈ S, (G.induce (↑S : Set V)).Reachable u ⟨v, hv⟩ := by
  classical
  unfold componentAt
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨w, hw⟩, h, rfl⟩
    exact ⟨hw, (Finset.mem_filter.mp h).2⟩
  · rintro ⟨hv, h⟩
    exact ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, rfl⟩

private theorem componentAt_eq_of_reachable {G : SimpleGraph V} {S : Finset V}
    {u v : {w // w ∈ S}} (h : (G.induce (↑S : Set V)).Reachable u v) :
    componentAt G S u = componentAt G S v := by
  ext w
  simp only [mem_componentAt]
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, h.symm.trans huw⟩,
    fun ⟨hw, hvw⟩ => ⟨hw, h.trans hvw⟩⟩

/-- The connected components of the graph induced on `S`, as finsets of vertices.
Taking the image discards duplicate reachability classes. -/
noncomputable def components [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) :=
  S.attach.image (componentAt G S)

variable [DecidableEq V]

private theorem mem_components {G : SimpleGraph V} {S A : Finset V} :
    A ∈ components G S ↔ ∃ u : {v // v ∈ S}, componentAt G S u = A := by
  simp [components]

theorem component_subset {G : SimpleGraph V} {S A : Finset V}
    (hA : A ∈ components G S) : A ⊆ S := by
  obtain ⟨u, rfl⟩ := mem_components.mp hA
  intro v hv
  exact (mem_componentAt.mp hv).choose

theorem components_union (G : SimpleGraph V) (S : Finset V) :
    (components G S).biUnion id = S := by
  ext v
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨A, hA, hv⟩
    exact component_subset hA hv
  · intro hv
    exact ⟨componentAt G S ⟨v, hv⟩, mem_components.mpr ⟨_, rfl⟩,
      mem_componentAt.mpr ⟨hv, SimpleGraph.Reachable.refl _⟩⟩

theorem components_separated {G : SimpleGraph V} {S A B : Finset V}
    (hA : A ∈ components G S) (hB : B ∈ components G S) (hne : A ≠ B) :
    Separated G A B := by
  obtain ⟨u, rfl⟩ := mem_components.mp hA
  obtain ⟨v, rfl⟩ := mem_components.mp hB
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro w hwA hwB
    obtain ⟨hw, huw⟩ := mem_componentAt.mp hwA
    obtain ⟨_, hvw⟩ := mem_componentAt.mp hwB
    exact hne (componentAt_eq_of_reachable (huw.trans hvw.symm))
  · intro a ha b hb hab
    obtain ⟨haS, hua⟩ := mem_componentAt.mp ha
    obtain ⟨hbS, hvb⟩ := mem_componentAt.mp hb
    have hadj : (G.induce (↑S : Set V)).Adj ⟨a, haS⟩ ⟨b, hbS⟩ := hab
    exact hne (componentAt_eq_of_reachable (hua.trans (hadj.reachable.trans hvb.symm)))

theorem components_nonempty {G : SimpleGraph V} {S A : Finset V}
    (hA : A ∈ components G S) : A.Nonempty := by
  obtain ⟨u, rfl⟩ := mem_components.mp hA
  exact ⟨u, mem_componentAt.mpr ⟨u.property, SimpleGraph.Reachable.refl _⟩⟩

end MarkovScattering


