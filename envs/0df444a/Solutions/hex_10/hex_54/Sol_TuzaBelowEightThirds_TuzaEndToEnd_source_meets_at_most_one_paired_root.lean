-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.source_meets_at_most_one_paired_root
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:24.50151+00:00
-- url     : https://prove2.me/submissions/90e046ab-ecdc-42cd-b721-394e6074f694

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


/-- Every 1-red triangle `q` (with `redCount O q = 1`) meets exactly two
distinct roots of `O` on its two blue edges. -/
theorem source_meets_exact_two_roots {G : SimpleGraph V} {O : Finset (Finset V)}
    (hO : IsTrianglePacking G O) {q : Finset V} (hq : q.card = 3) (hred : redCount O q = 1) :
    ∃ R₁ ∈ O, ∃ R₂ ∈ O, R₁ ≠ R₂ ∧
      ¬ Disjoint (triEdges q) (triEdges R₁) ∧
      ¬ Disjoint (triEdges q) (triEdges R₂) ∧
      ∀ R ∈ O, ¬ Disjoint (triEdges q) (triEdges R) → R = R₁ ∨ R = R₂ := by
  have hblue : blueCount O q = 2 := by
    have := blueCount_add_redCount (O := O) hq
    omega
  obtain ⟨e₁, e₂, hene, heq⟩ := Finset.card_eq_two.mp hblue
  have he1 : e₁ ∈ triEdges q ∩ packEdges O := heq ▸ Finset.mem_insert_self e₁ _
  have he2 : e₂ ∈ triEdges q ∩ packEdges O :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
  rw [Finset.mem_inter] at he1 he2
  obtain ⟨R₁, ⟨hR₁O, he1R₁⟩, hR₁u⟩ := exists_unique_owner_of_mem_packEdges hO he1.2
  obtain ⟨R₂, ⟨hR₂O, he2R₂⟩, hR₂u⟩ := exists_unique_owner_of_mem_packEdges hO he2.2
  have hRne : R₁ ≠ R₂ := by
    intro hEq
    subst hEq
    have hqeq : q = R₁ :=
      eq_of_two_edges_in_tri hq (hO.1 R₁ hR₁O).card_eq hene he1.1 he2.1 he1R₁ he2R₂
    have h0 := redCount_of_mem (hqeq ▸ hR₁O)
    omega
  refine ⟨R₁, hR₁O, R₂, hR₂O, hRne,
    fun hd => Finset.disjoint_left.mp hd he1.1 he1R₁,
    fun hd => Finset.disjoint_left.mp hd he2.1 he2R₂, ?_⟩
  intro R hRO hmeet
  rw [Finset.not_disjoint_iff] at hmeet
  obtain ⟨e, heq', heR⟩ := hmeet
  have he_in : e ∈ triEdges q ∩ packEdges O :=
    Finset.mem_inter.mpr ⟨heq', mem_packEdges_iff.mpr ⟨R, hRO, heR⟩⟩
  rw [heq, Finset.mem_insert, Finset.mem_singleton] at he_in
  rcases he_in with rfl | rfl
  · exact Or.inl (hR₁u R ⟨hRO, heR⟩)
  · exact Or.inr (hR₂u R ⟨hRO, heR⟩)

end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V}
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1)
    {q R₁ R₂ : Finset V} (hq : q ∈ Qs)
    (hR₁ : R₁ ∈ pairedRoots O A) (hR₂ : R₂ ∈ pairedRoots O A)
    (hm1 : ¬ Disjoint (triEdges q) (triEdges R₁))
    (hm2 : ¬ Disjoint (triEdges q) (triEdges R₂)) :
    R₁ = R₂ := by
  by_contra hne
  have hR₁O : R₁ ∈ O := pairedRoots_subset O A hR₁
  have hR₂O : R₂ ∈ O := pairedRoots_subset O A hR₂
  let A₁ := outerPageOf O A R₁
  let A₂ := outerPageOf O A R₂
  have hA₁ : A₁ ∈ A := outerPageOf_mem hR₁
  have hA₂ : A₂ ∈ A := outerPageOf_mem hR₂
  have hA₁₂_ne : A₁ ≠ A₂ := fun h => hne (outerPageOf_inj hO hAb hR₁ hR₂ h)
  have hqG : G.IsNClique 3 q := (isNClique_deleteEdges_iff.mp (hQ.1 q hq)).1
  have hqA : Disjoint (triEdges q) (packEdges A) := (isNClique_deleteEdges_iff.mp (hQ.1 q hq)).2
  let O_rem := (O.erase R₁).erase R₂
  have hO_rem_pack : IsTrianglePacking G O_rem :=
    hO.subset ((Finset.erase_subset R₂ _).trans (Finset.erase_subset R₁ O))
  have hA₁_disj : Disjoint (triEdges A₁) (packEdges O_rem) :=
    (outerPageOf_disjoint_O_erase hO hAb hR₁).mono_right (packEdges_mono (Finset.erase_subset _ _))
  have hA₂_disj : Disjoint (triEdges A₂) (packEdges O_rem) := by
    have hsub : O_rem ⊆ O.erase R₂ := by
      intro S hS
      rw [Finset.mem_erase, Finset.mem_erase] at hS
      exact Finset.mem_erase.mpr ⟨hS.1, hS.2.2⟩
    exact (outerPageOf_disjoint_O_erase hO hAb hR₂).mono_right (packEdges_mono hsub)
  have hq_disj : Disjoint (triEdges q) (packEdges O_rem) := by
    obtain ⟨S₁, hS₁, S₂, hS₂, hSne, hmS₁, hmS₂, hSall⟩ :=
      source_meets_exact_two_roots hO hqG.card_eq (hQr q hq)
    have h12 : (R₁ = S₁ ∧ R₂ = S₂) ∨ (R₁ = S₂ ∧ R₂ = S₁) := by
      rcases hSall R₁ hR₁O hm1 with rfl | rfl <;> rcases hSall R₂ hR₂O hm2 with rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hne rfl).elim
    rw [Finset.disjoint_left]
    intro e heq heOrem
    obtain ⟨R', hR'mem, heR'⟩ := mem_packEdges_iff.mp heOrem
    rw [Finset.mem_erase, Finset.mem_erase] at hR'mem
    have hR'eq := hSall R' hR'mem.2.2 (fun hd => Finset.disjoint_left.mp hd heq heR')
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hR'eq with rfl | rfl
      · exact hR'mem.2.1 rfl
      · exact hR'mem.1 rfl
    · rcases hR'eq with rfl | rfl
      · exact hR'mem.1 rfl
      · exact hR'mem.2.1 rfl
  have hd_A1_A2 : Disjoint (triEdges A₁) (triEdges A₂) := hA.2 hA₁ hA₂ hA₁₂_ne
  have hd_q_A1 : Disjoint (triEdges q) (triEdges A₁) :=
    hqA.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A₁, hA₁, he⟩)
  have hd_q_A2 : Disjoint (triEdges q) (triEdges A₂) :=
    hqA.mono_right (fun e he => mem_packEdges_iff.mpr ⟨A₂, hA₂, he⟩)
  have hO1 : IsTrianglePacking G (insert A₂ O_rem) := hO_rem_pack.insert (hA.1 A₂ hA₂) hA₂_disj
  have hA1_O1 : Disjoint (triEdges A₁) (packEdges (insert A₂ O_rem)) := by
    rw [packEdges_insert, Finset.disjoint_union_right]
    exact ⟨hd_A1_A2, hA₁_disj⟩
  have hO2 : IsTrianglePacking G (insert A₁ (insert A₂ O_rem)) := hO1.insert (hA.1 A₁ hA₁) hA1_O1
  have hq_O2 : Disjoint (triEdges q) (packEdges (insert A₁ (insert A₂ O_rem))) := by
    rw [packEdges_insert, packEdges_insert, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨hd_q_A1, hd_q_A2, hq_disj⟩
  have hO3 : IsTrianglePacking G (insert q (insert A₁ (insert A₂ O_rem))) :=
    hO2.insert hqG hq_O2
  have hn2 : A₂ ∉ O_rem := notMem_of_disjoint_packEdges (hA.1 A₂ hA₂).card_eq hA₂_disj
  have hn1 : A₁ ∉ insert A₂ O_rem := notMem_of_disjoint_packEdges (hA.1 A₁ hA₁).card_eq hA1_O1
  have hnq : q ∉ insert A₁ (insert A₂ O_rem) := notMem_of_disjoint_packEdges hqG.card_eq hq_O2
  have hR2_mem : R₂ ∈ O.erase R₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hR₂O⟩
  have hOcard_ge : 2 ≤ O.card := by
    have hsub : ({R₁, R₂} : Finset (Finset V)) ⊆ O := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hc
  have hle := hO_max _ hO3
  rw [Finset.card_insert_of_notMem hnq, Finset.card_insert_of_notMem hn1,
    Finset.card_insert_of_notMem hn2, Finset.card_erase_of_mem hR2_mem,
    Finset.card_erase_of_mem hR₁O] at hle
  omega
