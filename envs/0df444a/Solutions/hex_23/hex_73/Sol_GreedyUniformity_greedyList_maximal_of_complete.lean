-- Prove2me | solution 1 for GreedyUniformity.greedyList_maximal_of_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:48:19.034136+00:00
-- url     : https://prove2.me/submissions/766de5cd-ae89-4181-bf5b-2222e0f023fc

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Theorems.hex_83.hex_76.Thm_GreedyUniformity_greedyScan_mem_or_adj
public import Theorems.hex_36.hex_eb.Thm_GreedyUniformity_greedyList_independent

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (l : List V)
    (hall : ∀ v : V, v ∈ l) :
    IsMaximalIndependent G (greedyList G l) := by
  refine ⟨by simp, greedyList_independent G l, ?_⟩
  intro w _ hw
  rcases greedyScan_mem_or_adj G (∅ : Finset V) l (hall w) with hmem | ⟨u, hu, hadj⟩
  · exact (hw hmem).elim
  · exact ⟨u, hu, hadj⟩
end GreedyUniformity
