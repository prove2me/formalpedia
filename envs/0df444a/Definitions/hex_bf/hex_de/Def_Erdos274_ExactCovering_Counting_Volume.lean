-- Prove2me | Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
-- name    : Erdos274_ExactCovering_Counting_Volume
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:06:14.302586+00:00
-- url     : https://prove2.me/theorems/bfde642f-d876-581a-973c-d4e0ebb440c0
-- title:
--   Volume
-- statement:
--   Definitions and structural lemmas for Volume, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
set_option autoImplicit true
@[expose] public section
@[expose] public section
universe u v
open scoped BigOperators Cardinal Pointwise
namespace Erdos274
section FiniteGroups
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
variable {ι : Type v} [Fintype ι]
end FiniteGroups
namespace Group.ExactCovering
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
noncomputable def cellEquiv (P : Group.ExactCovering G ι) : (Σ i, P.parts i) ≃ G :=
  Equiv.ofBijective
    (fun x ↦ P.reps x.1 * (x.2 : G))
    (by
      constructor
      · rintro ⟨i, h⟩ ⟨j, k⟩ heq
        change P.reps i * (h : G) = P.reps j * (k : G) at heq
        have hhi : P.reps i * (h : G) ∈ P.reps i • (P.parts i : Set G) := by
          rw [mem_leftCoset_iff]
          change (P.reps i)⁻¹ * (P.reps i * (h : G)) ∈ P.parts i
          simpa only [inv_mul_cancel_left] using h.property
        have hkj : P.reps j * (k : G) ∈ P.reps j • (P.parts j : Set G) := by
          rw [mem_leftCoset_iff]
          change (P.reps j)⁻¹ * (P.reps j * (k : G)) ∈ P.parts j
          simpa only [inv_mul_cancel_left] using k.property
        have hij : i = j := by
          by_contra hij
          exact (Set.disjoint_left.mp
            (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij))
              hhi (by rw [heq]; exact hkj)
        subst j
        have hk : h = k := by
          apply Subtype.ext
          exact mul_left_cancel heq
        subst k
        rfl
      · intro g
        have hg : g ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by
          rw [P.covers]
          exact Set.mem_univ g
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
        let h : P.parts i :=
          ⟨(P.reps i)⁻¹ * g, (mem_leftCoset_iff (P.reps i)).mp hi⟩
        refine ⟨⟨i, h⟩, ?_⟩
        simp [h])
end Group.ExactCovering
end Erdos274


