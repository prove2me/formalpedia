-- Prove2me | solution 1 for GreedyUniformity.firstOfThreeOrders_swap_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:54:01.735989+00:00
-- url     : https://prove2.me/submissions/cfe1423e-602a-4cb2-9a18-78388fbb11c3

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Theorems.hex_74.hex_52.Thm_GreedyUniformity_mem_firstOfThreeOrders_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (a b c : V) :
    firstOfThreeOrders a b c = firstOfThreeOrders a c b := by
  classical
  ext l
  constructor
  · intro h
    rcases (mem_firstOfThreeOrders_iff).1 h with ⟨ho, hab, hac⟩
    exact (mem_firstOfThreeOrders_iff).2 ⟨ho, hac, hab⟩
  · intro h
    rcases (mem_firstOfThreeOrders_iff).1 h with ⟨ho, hac, hab⟩
    exact (mem_firstOfThreeOrders_iff).2 ⟨ho, hab, hac⟩
end GreedyUniformity
