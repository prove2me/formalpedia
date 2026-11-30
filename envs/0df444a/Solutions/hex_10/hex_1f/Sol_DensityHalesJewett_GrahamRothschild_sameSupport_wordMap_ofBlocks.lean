-- Prove2me | solution 1 for DensityHalesJewett.GrahamRothschild.sameSupport_wordMap_ofBlocks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:46.871996+00:00
-- url     : https://prove2.me/submissions/a87910eb-b0b1-4920-9a62-bc7bc7564007

module
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
public import Theorems.hex_5b.hex_fb.Thm_DensityHalesJewett_GrahamRothschild_ofBlocks_idxFun_of_mem
public import Theorems.hex_be.hex_67.Thm_DensityHalesJewett_GrahamRothschild_ofBlocks_idxFun_of_notMem
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.GrahamRothschild
open Subspace
variable {α ι C : Type*} [DecidableEq ι] {m n : ℕ}
variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : ∀ i j, i ≠ j → Disjoint (E i) (E j)}
namespace DensityHalesJewett.GrahamRothschild
theorem _root_.solution (x : Fin m → Option α) (J : Finset (Fin m))
    (hJ : ∀ j, j ∈ J ↔ x j = none) :
    SameSupport (wordMap (ofBlocks a₀ E hE hEE) x)
      fun i ↦ if i ∈ J.biUnion E then none else some a₀ := by
  have hite : ∀ i : ι, ((if i ∈ J.biUnion E then none else some a₀ : Option α) = none)
      ↔ i ∈ J.biUnion E := by
    intro i
    split <;> simp [*]
  intro i
  rw [wordMap]
  by_cases h : ∃ j, i ∈ E j
  · obtain ⟨j, hj⟩ := h
    rw [ofBlocks_idxFun_of_mem hj, Sum.elim_inr, ← hJ j, hite i, Finset.mem_biUnion]
    constructor
    · intro hjJ
      exact ⟨j, hjJ, hj⟩
    · rintro ⟨j', hj'J, hij'⟩
      by_contra hne
      refine Finset.disjoint_left.1 (hEE j j' ?_) hj hij'
      intro hjj'
      apply hne
      rw [hjj']
      exact hj'J
  · rw [not_exists] at h
    rw [ofBlocks_idxFun_of_notMem h, Sum.elim_inl, hite i]
    simp [Finset.mem_biUnion, h]
end DensityHalesJewett.GrahamRothschild
