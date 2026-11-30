-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.map_leftCosets_pairwiseDisjoint_iff_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:56.892375+00:00
-- url     : https://prove2.me/submissions/1e3a7f0c-0453-45e5-9d63-d5a1f36532cd

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
variable (P : Group.ExactCovering G ι)
namespace Erdos274.Group.ExactCovering
theorem _root_.solution
    {Q : Type*} [Group Q] (f : G →* Q) :
    (Set.univ : Set ι).PairwiseDisjoint (fun j ↦
      f (P.reps j) • ((P.parts j).map f : Set Q)) ↔
      ∀ j, f.ker ≤ P.parts j := by
  constructor
  · intro hpair j n hn
    let x := P.reps j * n
    have hfx : f x = f (P.reps j) := by
      simp [x, MonoidHom.mem_ker.mp hn]
    have hxjQ : f x ∈ f (P.reps j) • ((P.parts j).map f : Set Q) := by
      rw [hfx, mem_leftCoset_iff, inv_mul_cancel]
      exact Subgroup.mem_map.mpr ⟨1, (P.parts j).one_mem, by simp⟩
    have hxcover : x ∈ ⋃ k, P.reps k • (P.parts k : Set G) := by
      rw [P.covers]
      exact Set.mem_univ x
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxcover
    have hxkQ : f x ∈ f (P.reps k) • ((P.parts k).map f : Set Q) := by
      rw [mem_leftCoset_iff]
      apply Subgroup.mem_map.mpr
      refine ⟨(P.reps k)⁻¹ * x,
        (mem_leftCoset_iff (P.reps k)).mp hxk, ?_⟩
      simp
    have hkj : k = j := by
      by_contra hne
      exact (Set.disjoint_left.mp
        (hpair (Set.mem_univ k) (Set.mem_univ j) hne)) hxkQ hxjQ
    subst k
    simpa [x] using (mem_leftCoset_iff (P.reps j)).mp hxk
  · intro hker j _ k _ hjk
    change Disjoint
      (f (P.reps j) • ((P.parts j).map f : Set Q))
      (f (P.reps k) • ((P.parts k).map f : Set Q))
    rw [Set.disjoint_left]
    intro y hyj hyk
    rw [mem_leftCoset_iff] at hyj
    obtain ⟨h, hh, hfh⟩ := Subgroup.mem_map.mp hyj
    let x := P.reps j * h
    have hfx : f x = y := by
      simp [x, hfh]
    have hxj : x ∈ P.reps j • (P.parts j : Set G) := by
      rw [mem_leftCoset_iff]
      simpa [x] using hh
    have hxk : x ∈ P.reps k • (P.parts k : Set G) := by
      have hximage : f x ∈
          f (P.reps k) • ((P.parts k).map f : Set Q) := by
        simpa only [hfx] using hyk
      have hxpre : x ∈ f ⁻¹'
          (f (P.reps k) • ((P.parts k).map f : Set Q)) := hximage
      rwa [preimage_map_leftCoset f (P.parts k) (hker k) (P.reps k)] at hxpre
    exact (Set.disjoint_left.mp
      (P.disjoint (Set.mem_univ j) (Set.mem_univ k) hjk)) hxj hxk
end Erdos274.Group.ExactCovering
