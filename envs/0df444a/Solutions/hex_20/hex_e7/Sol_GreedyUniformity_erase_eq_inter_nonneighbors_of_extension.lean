-- Prove2me | solution 1 for GreedyUniformity.erase_eq_inter_nonneighbors_of_extension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:55:07.795912+00:00
-- url     : https://prove2.me/submissions/55f4a03e-641b-4d26-ae54-e85a4c86895b

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V)
    {S I K : Finset V} {z : V}
    (hI : IsMaximalIndependentOn G S I) (hz : z ∈ I)
    (hK : IsMaximalIndependentOn G (S.erase z) K)
    (hsub : I.erase z ⊆ K) :
    I.erase z = K ∩ nonneighborsIn G (S.erase z) z := by
  classical
  ext x
  constructor
  · intro hx
    have hxe := Finset.mem_erase.mp hx
    have hxK : x ∈ K := hsub hx
    have hxNoAdj : ¬ G.Adj z x :=
      hI.2.1 hz hxe.2
    exact Finset.mem_inter.mpr
      ⟨hxK, by
        simp only [nonneighborsIn, Finset.mem_filter]
        exact ⟨Finset.mem_erase.mpr ⟨hxe.1, hI.1 hxe.2⟩, hxNoAdj⟩⟩
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxK, hxF⟩
    have hxF' :
        x ∈ S.erase z ∧ ¬ G.Adj z x := by
      simpa only [nonneighborsIn, Finset.mem_filter] using hxF
    rcases hxF' with ⟨hxSz, hxNoAdj⟩
    rcases Finset.mem_erase.mp hxSz with ⟨hxne, hxS⟩
    have hxI : x ∈ I := by
      by_contra hxi
      rcases hI.2.2 hxS hxi with ⟨a, haI, hadj⟩
      have haz : a ≠ z := by
        intro haz
        subst a
        exact hxNoAdj hadj
      have haErase : a ∈ I.erase z :=
        Finset.mem_erase.mpr ⟨haz, haI⟩
      exact hK.2.1 (hsub haErase) hxK hadj
    exact Finset.mem_erase.mpr ⟨hxne, hxI⟩
end GreedyUniformity
