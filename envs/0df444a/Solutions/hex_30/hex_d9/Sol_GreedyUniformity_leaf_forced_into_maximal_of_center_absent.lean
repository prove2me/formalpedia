-- Prove2me | solution 1 for GreedyUniformity.leaf_forced_into_maximal_of_center_absent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:01:03.095761+00:00
-- url     : https://prove2.me/submissions/46663351-d91f-4a6c-9f77-acff33179e21

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_1b.hex_ba.Thm_GreedyUniformity_pendantLeaves_unique_neighbor
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff


attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution
    {y z l : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    {I : Finset V} (hI : IsMaximalIndependent G I)
    (hyI : y ∉ I) (hl : l ∈ pendantLeaves G y z) :
    l ∈ I := by
  by_contra hlI
  rcases hI.2.2 (by simp) hlI with ⟨a, haI, hal⟩
  have hay : a = y :=
    pendantLeaves_unique_neighbor G hleaf hl (G.adj_symm hal)
  exact hyI (hay ▸ haI)
end GreedyUniformity
