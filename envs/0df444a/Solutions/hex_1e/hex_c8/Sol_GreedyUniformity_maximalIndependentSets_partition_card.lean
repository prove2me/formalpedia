-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentSets_partition_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:00:02.803397+00:00
-- url     : https://prove2.me/submissions/9ff613ff-0a25-43d3-a221-e3f1ed6ba866

module
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) (y : V) :
    (maximalIndependentSetsContaining G y).card +
      (maximalIndependentSetsExcluding G y).card =
        (maximalIndependentSets G).card := by
  classical
  simpa [maximalIndependentSetsContaining, maximalIndependentSetsExcluding] using
    (Finset.card_filter_add_card_filter_not
      (s := maximalIndependentSets G) (p := fun I : Finset V => y ∈ I))
end GreedyUniformity
