-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.subgroup_le_part_of_le_other_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:19:56.63143+00:00
-- url     : https://prove2.me/submissions/21396978-d554-4a99-b399-901b4e5018e4

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Tactic.Linarith
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
namespace Erdos274.Group.ExactCovering
theorem _root_.solution (k : ι) (K : Subgroup G)
    (hK : ∀ i, i ≠ k → K ≤ P.parts i) :
    K ≤ P.parts k := by
  intro z hzK
  have hcover : P.reps k * z ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by
    rw [P.covers]
    exact Set.mem_univ _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcover
  have hik : i = k := by
    by_contra hik
    have hzi : z ∈ P.parts i := hK i hik hzK
    have hrep_i : P.reps k ∈ P.reps i • (P.parts i : Set G) := by
      rw [mem_leftCoset_iff] at hi ⊢
      have hmul := (P.parts i).mul_mem hi ((P.parts i).inv_mem hzi)
      have heq :
          (P.reps i)⁻¹ * (P.reps k * z) * z⁻¹ =
            (P.reps i)⁻¹ * P.reps k := by
        group
      rwa [heq] at hmul
    have hrep_k : P.reps k ∈ P.reps k • (P.parts k : Set G) := by
      rw [mem_leftCoset_iff]
      simp
    exact (Set.disjoint_left.mp
      (P.disjoint (Set.mem_univ i) (Set.mem_univ k) hik)) hrep_i hrep_k
  subst i
  rw [mem_leftCoset_iff] at hi
  simpa using hi
end Erdos274.Group.ExactCovering
