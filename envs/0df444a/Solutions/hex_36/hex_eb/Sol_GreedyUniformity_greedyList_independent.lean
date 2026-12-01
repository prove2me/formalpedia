-- Prove2me | solution 1 for GreedyUniformity.greedyList_independent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:47:35.461706+00:00
-- url     : https://prove2.me/submissions/287a56d9-fb19-40a5-bf30-09d10af4ffc6

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Theorems.hex_75.hex_92.Thm_GreedyUniformity_greedyScan_independent

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (l : List V) :
    IsIndependent G (greedyList G l) := by
  apply greedyScan_independent G
  intro a ha
  simp at ha
end GreedyUniformity
