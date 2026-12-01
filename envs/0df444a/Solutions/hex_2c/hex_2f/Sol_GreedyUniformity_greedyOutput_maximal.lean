-- Prove2me | solution 1 for GreedyUniformity.greedyOutput_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:49:13.346305+00:00
-- url     : https://prove2.me/submissions/3bb72620-40bb-4bde-87d3-46b10a480563

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Theorems.hex_23.hex_73.Thm_GreedyUniformity_greedyList_maximal_of_complete
public import Theorems.hex_d5.hex_5d.Thm_GreedyUniformity_isVertexOrder_complete

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) {l : List V}
    (hl : IsVertexOrder l) :
    IsMaximalIndependent G (greedyOutput G l) := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  exact greedyList_maximal_of_complete G l (isVertexOrder_complete hl)
end GreedyUniformity
