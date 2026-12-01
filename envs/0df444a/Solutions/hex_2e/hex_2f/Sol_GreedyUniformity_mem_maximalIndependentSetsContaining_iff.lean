-- Prove2me | solution 1 for GreedyUniformity.mem_maximalIndependentSetsContaining_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:53:53.637906+00:00
-- url     : https://prove2.me/submissions/390adbf6-eb1c-44e5-9382-a982f863abb8

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution {y : V} {I : Finset V} :
    I ∈ maximalIndependentSetsContaining G y ↔
      IsMaximalIndependent G I ∧ y ∈ I := by
  classical
  simp [maximalIndependentSetsContaining, mem_maximalIndependentSets_iff]
end GreedyUniformity
