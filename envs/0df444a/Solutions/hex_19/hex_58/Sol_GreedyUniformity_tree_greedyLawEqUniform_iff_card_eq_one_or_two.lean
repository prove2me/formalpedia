-- Prove2me | solution 1 for GreedyUniformity.tree_greedyLawEqUniform_iff_card_eq_one_or_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:17:14.8695+00:00
-- url     : https://prove2.me/submissions/f47133b5-2035-4858-b1aa-47ab6e73ca85

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
public import Theorems.hex_d5.hex_63.Thm_GreedyUniformity_tree_uniformFibres_iff_card_eq_one_or_two
public import Theorems.hex_f7.hex_24.Thm_GreedyUniformity_uniformFibres_iff_greedyLawEqUniform


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    GreedyLawEqUniform G ↔
      Fintype.card V = 1 ∨ Fintype.card V = 2 := by
  rw [← uniformFibres_iff_greedyLawEqUniform G]
  exact tree_uniformFibres_iff_card_eq_one_or_two G hT
end GreedyUniformity
