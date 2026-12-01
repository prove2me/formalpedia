-- Prove2me | solution 1 for GreedyUniformity.not_precedes_reverse_of_isVertexOrder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:09:22.139689+00:00
-- url     : https://prove2.me/submissions/91493662-6a27-4f8f-a8dd-7b994830f6a3

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Theorems.hex_93.hex_d1.Thm_GreedyUniformity_isVertexOrder_nodup
public import Theorems.hex_3d.hex_3c.Thm_GreedyUniformity_precedes_idxOf_lt


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    {order : List V} (horder : IsVertexOrder order)
    {x y : V} (hxy : x ≠ y)
    (hxyPrec : Precedes order x y) :
    ¬ Precedes order y x := by
  intro hyxPrec
  have hnodup := isVertexOrder_nodup horder
  have hlt := precedes_idxOf_lt hnodup hxyPrec
  have hgt := precedes_idxOf_lt hnodup hyxPrec
  exact (Nat.lt_asymm hlt hgt)
end GreedyUniformity
