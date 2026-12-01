-- Prove2me | solution 1 for GreedyUniformity.pendantLeaves_eq_singleton_of_card_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:58:35.833328+00:00
-- url     : https://prove2.me/submissions/5bc02ae7-44e5-472d-9d34-4e738cba889d

module
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution
    {y z x : V} (hx : x ∈ pendantLeaves G y z)
    (hcard : (pendantLeaves G y z).card = 1) :
    pendantLeaves G y z = {x} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨hx, ?_⟩
  intro w hw
  exact Finset.card_le_one.1 hcard.le w hw x hx
end GreedyUniformity
