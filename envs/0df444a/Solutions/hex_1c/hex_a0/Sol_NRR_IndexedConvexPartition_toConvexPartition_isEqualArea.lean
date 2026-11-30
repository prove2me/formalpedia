-- Prove2me | solution 1 for NRR.IndexedConvexPartition.toConvexPartition_isEqualArea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:48.052353+00:00
-- url     : https://prove2.me/submissions/2a7d08de-3d3d-4872-a9dd-9d55ab147f0f

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition

set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}
namespace NRR.IndexedConvexPartition
theorem _root_.solution
    [Fintype ι] (P : IndexedConvexPartition K ι)
    (hP : P.IsEqualArea) :
    P.toConvexPartition.IsEqualArea := by
  intro i j
  exact hP _ _
end NRR.IndexedConvexPartition
