-- Prove2me | solution 1 for GreedyUniformity.connected_graph_eq_top_of_card_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:02:34.407317+00:00
-- url     : https://prove2.me/submissions/d09e1e66-c7bb-4c07-97e8-6957c7387d3e

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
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
    (G : SimpleGraph V) (hconn : G.Connected)
    (hcard : Fintype.card V = 2) :
    G = ⊤ := by
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · intro huv
    exact huv.ne
  · intro huv
    obtain ⟨p, hp⟩ := hconn.exists_isPath u v
    have hlt : p.length < 2 := by
      simpa [hcard] using hp.length_lt
    have hne : p.length ≠ 0 := by
      intro hz
      apply huv
      exact SimpleGraph.Walk.exists_length_eq_zero_iff.1 ⟨p, hz⟩
    have hone : p.length = 1 := by omega
    exact SimpleGraph.Walk.exists_length_eq_one_iff.1 ⟨p, hone⟩
end GreedyUniformity
