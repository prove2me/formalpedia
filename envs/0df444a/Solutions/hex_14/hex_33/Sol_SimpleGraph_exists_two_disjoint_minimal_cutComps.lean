-- Prove2me | solution 1 for SimpleGraph.exists_two_disjoint_minimal_cutComps
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:44:06.626141+00:00
-- url     : https://prove2.me/submissions/8f42ea69-f572-4798-9e57-28e6ac915c1c

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks
import Theorems.hex_fc.hex_96.Thm_SimpleGraph_exists_isCutComp_of_not_connected
import Theorems.hex_49.hex_62.Thm_SimpleGraph_not_cut_of_minimal_isCutComp

section
open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

end Helpers

section NonRegular

variable {V : Type*}

end NonRegular

section Brooks

variable {V : Type*}

end Brooks

section IndepBound

variable {V : Type*}

end IndepBound

end SimpleGraph
end

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution [Fintype V] {H : SimpleGraph V}
    (hHconn : H.Connected) (hcard : 3 ≤ Fintype.card V)
    {c₀ : V} (hc₀ : ¬ (H.induce ({c₀}ᶜ : Set V)).Connected) :
    ∃ (c₁ c₂ : V) (S₁ S₂ : Finset V), IsCutComp H c₁ S₁ ∧ IsCutComp H c₂ S₂ ∧
      (∀ y ∈ S₂, y ≠ c₁ ∧ y ∉ S₁) ∧
      (∀ x ∈ S₁, (H.induce ({x}ᶜ : Set V)).Connected) ∧
      (∀ y ∈ S₂, (H.induce ({y}ᶜ : Set V)).Connected) := by
  classical
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ≠ c₀ := by
    by_contra hall; push Not at hall
    have := Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm; omega
  obtain ⟨S₀, _, hS₀⟩ := exists_isCutComp_of_not_connected hw₀ hc₀
  have hex₁ : ∃ n, ∃ c S, IsCutComp H c S ∧ #S = n := ⟨#S₀, c₀, S₀, hS₀, rfl⟩
  obtain ⟨c₁, S₁, hS₁, hcard₁⟩ := Nat.find_spec hex₁
  have hmin₁ : ∀ c' S', IsCutComp H c' S' → S' ⊆ Finset.univ → #S₁ ≤ #S' := fun c' S' hS' _ ↦
    hcard₁ ▸ Nat.find_min' hex₁ ⟨c', S', hS', rfl⟩
  let R : Finset V := (insert c₁ S₁)ᶜ
  obtain ⟨w₁, hw₁_ne, hw₁_notS₁⟩ := hS₁.exists_outside
  have hnc₁ : ¬ (H.induce ({c₁}ᶜ : Set V)).Connected := by
    intro hc
    obtain ⟨a, haS₁⟩ := hS₁.nonempty
    obtain ⟨p⟩ := hc ⟨a, fun h ↦ hS₁.notMem (h ▸ haS₁)⟩ ⟨w₁, hw₁_ne⟩
    obtain ⟨x, hxS₁, y, hyS₁, hxy⟩ :=
      exists_adj_mem_notMem_of_walk (S := {z : ({c₁}ᶜ : Set V) | z.1 ∈ S₁}) p haS₁ hw₁_notS₁
    exact (hS₁.boundary x.1 hxS₁ y.1 hxy).elim y.2 hyS₁
  obtain ⟨S_out, hw₁_out, hS_out⟩ := exists_isCutComp_of_not_connected hw₁_ne hnc₁
  have hS_out_sub : S_out ⊆ R := by
    intro z hz
    rw [Finset.mem_compl, Finset.mem_insert, not_or]
    refine ⟨fun h ↦ hS_out.notMem (h ▸ hz), fun hzS₁ ↦ ?_⟩
    obtain ⟨p⟩ := hS_out.connected ⟨z, hz⟩ ⟨w₁, hw₁_out⟩
    obtain ⟨a, haS₁, b, hbS₁, hab⟩ :=
      exists_adj_mem_notMem_of_walk (S := {q : (S_out : Set V) | q.1 ∈ S₁}) p hzS₁ hw₁_notS₁
    exact (hS₁.boundary a.1 haS₁ b.1 hab).elim (fun h ↦ hS_out.notMem (h ▸ b.2)) hbS₁
  have hex₂ : ∃ n, ∃ c S, IsCutComp H c S ∧ S ⊆ R ∧ #S = n :=
    ⟨#S_out, c₁, S_out, hS_out, hS_out_sub, rfl⟩
  obtain ⟨c₂, S₂, hS₂, hS₂_sub, hcard₂⟩ := Nat.find_spec hex₂
  have hmin₂ : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S₂ ≤ #S' := fun c' S' hS' hsub' ↦
    hcard₂ ▸ Nat.find_min' hex₂ ⟨c', S', hS', hsub', rfl⟩
  exact ⟨c₁, c₂, S₁, S₂, hS₁, hS₂,
    fun y hy ↦ by simpa only [Finset.mem_insert, not_or] using Finset.mem_compl.mp (hS₂_sub hy),
    fun x hx ↦ not_cut_of_minimal_isCutComp hHconn hS₁ (Finset.subset_univ S₁) hmin₁ hx,
    fun y hy ↦ not_cut_of_minimal_isCutComp hHconn hS₂ hS₂_sub hmin₂ hy⟩
