-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderArmFlip_leaf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:08:07.10316+00:00
-- url     : https://prove2.me/submissions/662dd16c-70b8-492f-ae2c-d72de878f612

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (D : Finset (Fin k)) (r : Fin l) :
    mixedSpiderArmFlip (l := l) D (leaf r) = leaf r := rfl
end GreedyUniformity
