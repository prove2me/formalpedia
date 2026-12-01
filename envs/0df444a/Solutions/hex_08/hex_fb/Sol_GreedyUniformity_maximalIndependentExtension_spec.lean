-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentExtension_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:54:52.948096+00:00
-- url     : https://prove2.me/submissions/98e73cac-590e-46d8-a230-1547b03850fe

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V)
    {S J : Finset V} (hJS : J ⊆ S) (hJ : IsIndependent G J) :
    IsMaximalIndependentOn G S (maximalIndependentExtension G S J) ∧
      J ⊆ maximalIndependentExtension G S J := by
  classical
  unfold maximalIndependentExtension
  rw [dif_pos ⟨hJS, hJ⟩]
  exact (exists_maximalIndependentOn_superset G hJS hJ).choose_spec
end GreedyUniformity
