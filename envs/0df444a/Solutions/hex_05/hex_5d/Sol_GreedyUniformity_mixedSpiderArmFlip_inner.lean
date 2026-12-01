-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderArmFlip_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:09:50.64283+00:00
-- url     : https://prove2.me/submissions/5885045a-b562-4a4a-b576-3eadb7edbe2f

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
    (D : Finset (Fin k)) (i : Fin k) :
    mixedSpiderArmFlip (l := l) D (inner i) =
      if i ∈ D then outer i else inner i := rfl
end GreedyUniformity
