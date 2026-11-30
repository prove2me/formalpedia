-- Prove2me | solution 1 for NRR.IndexedConvexPartition.castBody_isEqualArea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:39.277211+00:00
-- url     : https://prove2.me/submissions/53b08ccd-37cc-4d37-a168-7859c947a3cd

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition

set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}
namespace NRR.IndexedConvexPartition
theorem _root_.solution
    (h : K = L) (P : IndexedConvexPartition K ι) :
    (P.castBody h).IsEqualArea ↔ P.IsEqualArea := by
  cases h
  rfl
end NRR.IndexedConvexPartition
