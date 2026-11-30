-- Prove2me | Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
-- name    : Erdos274_ExactCovering_Quotient
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:05:21.962278+00:00
-- url     : https://prove2.me/theorems/e75ea60d-ef39-57ce-92b5-ee9dbb0e80d6
-- title:
--   Quotient
-- statement:
--   Definitions and structural lemmas for Quotient, from Jostamon (Jostamon/erdos274-hs-solvable; see pinned Apache-2.0 LICENSE and README.md)'s pinned Herzog-Schönheim conjecture and Erdős problem 274 for all solvable groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Quotient.lean

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Theorems.hex_f5.hex_ab.Thm_Erdos274_Group_ExactCovering_commonCore_le_part

set_option autoImplicit true
@[expose] public section
@[expose] public section
universe u v
open scoped Cardinal Pointwise
namespace Erdos274
section ExactCovering
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
namespace Group.ExactCovering
variable (P : Group.ExactCovering G ι)
theorem preimage_map_leftCoset {Q : Type*} [Group Q] (f : G →* Q)
    (H : Subgroup G) (hker : f.ker ≤ H) (g : G) :
    f ⁻¹' (f g • (H.map f : Set Q)) = g • (H : Set G) := by
  ext x
  change f x ∈ f g • (H.map f : Set Q) ↔ x ∈ g • (H : Set G)
  rw [mem_leftCoset_iff, mem_leftCoset_iff, ← map_inv, ← map_mul]
  change g⁻¹ * x ∈ (H.map f).comap f ↔ g⁻¹ * x ∈ H
  rw [Subgroup.comap_map_eq, sup_eq_left.mpr hker]
variable (P : Group.ExactCovering G ι)
def map {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (hker : ∀ i, f.ker ≤ P.parts i) : Group.ExactCovering Q ι where
  parts i := (P.parts i).map f
  reps i := f (P.reps i)
  nonempty _ := OneMemClass.coe_nonempty _
  disjoint := by
    intro i _ j _ hij
    change Disjoint
      (f (P.reps i) • ((P.parts i).map f : Set Q))
      (f (P.reps j) • ((P.parts j).map f : Set Q))
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨y, rfl⟩ := hf x
    have hyi : y ∈ P.reps i • (P.parts i : Set G) := by
      have : y ∈ f ⁻¹' (f (P.reps i) • ((P.parts i).map f : Set Q)) := hxi
      rwa [preimage_map_leftCoset f (P.parts i) (hker i) (P.reps i)] at this
    have hyj : y ∈ P.reps j • (P.parts j : Set G) := by
      have : y ∈ f ⁻¹' (f (P.reps j) • ((P.parts j).map f : Set Q)) := hxj
      rwa [preimage_map_leftCoset f (P.parts j) (hker j) (P.reps j)] at this
    exact (Set.disjoint_left.mp
      (P.disjoint (Set.mem_univ i) (Set.mem_univ j) hij)) hyi hyj
  covers := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨y, rfl⟩ := hf x
    have hy : y ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by
      rw [P.covers]
      exact Set.mem_univ y
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have : y ∈ f ⁻¹' (f (P.reps i) • ((P.parts i).map f : Set Q)) := by
      rwa [preimage_map_leftCoset f (P.parts i) (hker i) (P.reps i)]
    exact this
def quotient (N : Subgroup G) [N.Normal] (hfull : ∀ j, N ≤ P.parts j) :
    Group.ExactCovering (G ⧸ N) ι :=
  P.map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) fun j ↦ by
    rw [QuotientGroup.ker_mk']
    exact hfull j
def finiteQuotientCover : Group.ExactCovering (G ⧸ P.commonCore) ι :=
  P.quotient P.commonCore P.commonCore_le_part
end Group.ExactCovering
end ExactCovering
end Erdos274


