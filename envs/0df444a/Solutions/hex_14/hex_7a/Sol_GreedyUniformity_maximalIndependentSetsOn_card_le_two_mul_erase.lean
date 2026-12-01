-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentSetsOn_card_le_two_mul_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:56:47.798182+00:00
-- url     : https://prove2.me/submissions/a3164abb-f8dc-46d5-bf36-d8294068fe18

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Theorems.hex_dc.hex_b1.Thm_GreedyUniformity_isIndependent_mono
public import Theorems.hex_08.hex_fb.Thm_GreedyUniformity_maximalIndependentExtension_spec
public import Theorems.hex_9c.hex_9c.Thm_GreedyUniformity_maximalIndependentOn_erase_of_not_mem
public import Theorems.hex_20.hex_e7.Thm_GreedyUniformity_erase_eq_inter_nonneighbors_of_extension
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) (S : Finset V) (z : V) :
    (maximalIndependentSetsOn G S).card ≤
      2 * (maximalIndependentSetsOn G (S.erase z)).card := by
  classical
  let A := maximalIndependentSetsOn G S
  let B := maximalIndependentSetsOn G (S.erase z)
  let encode : Finset V → Bool × Finset V := fun I =>
    if z ∈ I then
      (true, maximalIndependentExtension G (S.erase z) (I.erase z))
    else
      (false, I)
  have hmaps :
      Set.MapsTo encode (A : Set (Finset V))
        ((((Finset.univ : Finset Bool) ×ˢ B) :
          Finset (Bool × Finset V)) : Set (Bool × Finset V)) := by
    intro I hIA
    have hI : IsMaximalIndependentOn G S I := by
      exact (mem_maximalIndependentSetsOn_iff G).1 hIA
    change encode I ∈ ((Finset.univ : Finset Bool) ×ˢ B)
    rw [Finset.mem_product]
    constructor
    · exact Finset.mem_univ _
    · by_cases hz : z ∈ I
      · rw [show encode I =
          (true, maximalIndependentExtension G (S.erase z) (I.erase z)) by
            simp [encode, hz]]
        simp only
        have hsub : I.erase z ⊆ S.erase z := by
          intro x hx
          have hxe := Finset.mem_erase.mp hx
          exact Finset.mem_erase.mpr ⟨hxe.1, hI.1 hxe.2⟩
        have hind : IsIndependent G (I.erase z) :=
          isIndependent_mono G hI.2.1 (Finset.erase_subset z I)
        exact (mem_maximalIndependentSetsOn_iff G).2
          (maximalIndependentExtension_spec G hsub hind).1
      · rw [show encode I = (false, I) by simp [encode, hz]]
        exact (mem_maximalIndependentSetsOn_iff G).2
          (maximalIndependentOn_erase_of_not_mem G hI hz)
  have hinj : (A : Set (Finset V)).InjOn encode := by
    intro I hIA J hJA heq
    have hI : IsMaximalIndependentOn G S I :=
      (mem_maximalIndependentSetsOn_iff G).1 hIA
    have hJ : IsMaximalIndependentOn G S J :=
      (mem_maximalIndependentSetsOn_iff G).1 hJA
    by_cases hi : z ∈ I
    · by_cases hj : z ∈ J
      · have hsecond := congrArg Prod.snd heq
        have hKIJ :
            maximalIndependentExtension G (S.erase z) (I.erase z) =
              maximalIndependentExtension G (S.erase z) (J.erase z) := by
          simpa [encode, hi, hj] using hsecond
        have hIsub : I.erase z ⊆ S.erase z := by
          intro x hx
          have hxe := Finset.mem_erase.mp hx
          exact Finset.mem_erase.mpr ⟨hxe.1, hI.1 hxe.2⟩
        have hJsub : J.erase z ⊆ S.erase z := by
          intro x hx
          have hxe := Finset.mem_erase.mp hx
          exact Finset.mem_erase.mpr ⟨hxe.1, hJ.1 hxe.2⟩
        have hIind : IsIndependent G (I.erase z) :=
          isIndependent_mono G hI.2.1 (Finset.erase_subset z I)
        have hJind : IsIndependent G (J.erase z) :=
          isIndependent_mono G hJ.2.1 (Finset.erase_subset z J)
        have hIspec :=
          maximalIndependentExtension_spec G hIsub hIind
        have hJspec :=
          maximalIndependentExtension_spec G hJsub hJind
        have hIrec :=
          erase_eq_inter_nonneighbors_of_extension G hI hi hIspec.1 hIspec.2
        have hJrec :=
          erase_eq_inter_nonneighbors_of_extension G hJ hj hJspec.1 hJspec.2
        have herase : I.erase z = J.erase z := by
          rw [hIrec, hJrec, hKIJ]
        calc
          I = insert z (I.erase z) := (Finset.insert_erase hi).symm
          _ = insert z (J.erase z) := congrArg (insert z) herase
          _ = J := Finset.insert_erase hj
      · exfalso
        have hfirst := congrArg Prod.fst heq
        simpa [encode, hi, hj] using hfirst
    · by_cases hj : z ∈ J
      · exfalso
        have hfirst := congrArg Prod.fst heq
        simpa [encode, hi, hj] using hfirst
      · have hsecond := congrArg Prod.snd heq
        simpa [encode, hi, hj] using hsecond
  have hcard :
      A.card ≤ ((Finset.univ : Finset Bool) ×ˢ B).card :=
    Finset.card_le_card_of_injOn encode hmaps hinj
  simpa [A, B, Finset.card_product, Nat.mul_comm] using hcard
end GreedyUniformity
