-- Prove2me | solution 1 for GreedyUniformity.tree_isK1OrK2_iff_card_eq_one_or_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:03:19.511178+00:00
-- url     : https://prove2.me/submissions/2e407e27-5838-4ee4-a6ba-9ff06fe011a8

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
public import Theorems.hex_ab.hex_31.Thm_GreedyUniformity_graph_eq_top_of_card_eq_one
public import Theorems.hex_2c.hex_11.Thm_GreedyUniformity_connected_graph_eq_top_of_card_eq_two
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
    (G : SimpleGraph V) (hT : G.IsTree) :
    IsK1OrK2 G ↔ Fintype.card V = 1 ∨ Fintype.card V = 2 := by
  constructor
  · intro hK
    rcases hK with hK1 | hK2
    · rcases hK1 with ⟨e⟩
      left
      simpa using SimpleGraph.Iso.card_eq e
    · rcases hK2 with ⟨e⟩
      right
      simpa using SimpleGraph.Iso.card_eq e
  · rintro (h1 | h2)
    · left
      let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq h1
      have hG : G = ⊤ := graph_eq_top_of_card_eq_one G h1
      refine ⟨?_⟩
      rw [hG]
      exact SimpleGraph.Iso.completeGraph e
    · right
      let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
      have hG : G = ⊤ :=
        connected_graph_eq_top_of_card_eq_two G hT.connected h2
      refine ⟨?_⟩
      rw [hG]
      exact SimpleGraph.Iso.completeGraph e
end GreedyUniformity
