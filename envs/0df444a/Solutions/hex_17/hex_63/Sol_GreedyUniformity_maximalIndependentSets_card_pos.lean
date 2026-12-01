-- Prove2me | solution 1 for GreedyUniformity.maximalIndependentSets_card_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:53:14.56902+00:00
-- url     : https://prove2.me/submissions/d5a204cf-c184-49d0-9fae-5d892138310f

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_6f.hex_6a.Thm_GreedyUniformity_maximalIndependentSets_nonempty

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) :
    0 < (maximalIndependentSets G).card := by
  exact Finset.card_pos.mpr (maximalIndependentSets_nonempty G)
end GreedyUniformity
