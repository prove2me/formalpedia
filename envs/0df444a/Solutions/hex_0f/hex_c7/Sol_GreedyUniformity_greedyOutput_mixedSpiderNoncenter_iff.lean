-- Prove2me | solution 1 for GreedyUniformity.greedyOutput_mixedSpiderNoncenter_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:09:32.255875+00:00
-- url     : https://prove2.me/submissions/8916acda-71c9-4da9-8c91-13d205547b82

module
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Theorems.hex_15.hex_61.Thm_GreedyUniformity_priorityCertificate_mixedSpiderNoncenter_iff
public import Theorems.hex_b5.hex_bf.Thm_GreedyUniformity_priorityCertificate_iff_greedyOutput_eq


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (hl : 0 < l) (S : Finset (Fin k))
    {order : List (MixedSpiderVertex k l)} (horder : IsVertexOrder order) :
    greedyOutput (mixedSpider k l) order =
        mixedSpiderNoncenterSet (l := l) S ↔
      MixedSpiderNoncenterOrderCertificate S order := by
  rw [← priorityCertificate_iff_greedyOutput_eq (mixedSpider k l) horder]
  exact priorityCertificate_mixedSpiderNoncenter_iff hl S order
end GreedyUniformity
