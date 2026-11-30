-- Prove2me | solution 1 for NRR.IndexedConvexPartition.reindex_hasEqualPerimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:22:50.294346+00:00
-- url     : https://prove2.me/submissions/61d9aa71-d5a7-4292-9a5f-dc7de442c047

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition

set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}
namespace NRR.IndexedConvexPartition
theorem _root_.solution
    (P : IndexedConvexPartition K ι) (e : κ ≃ ι)
    (hP : P.HasEqualPerimeter) :
    (P.reindex e).HasEqualPerimeter := by
  intro i j
  exact hP (e i) (e j)
end NRR.IndexedConvexPartition
