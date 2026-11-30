-- Prove2me | solution 1 for V7.Stage1E03.sourceEstimateState_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:08:22.339609+00:00
-- url     : https://prove2.me/submissions/6c8a7f5f-dc5a-4b01-807c-063d75dc75c9

import Definitions.hex_bb.hex_7f.Def_V7_Proofs_Stage1E03_Ledger
import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData

set_option autoImplicit true
open scoped BigOperators
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (oracle : PairOracle d) (M : ℝ)
    (x0 : Point d) (k : ℕ) :
    sourceEstimateState oracle M x0 (k + 1) =
      nextEstimateState M x0 k (sourceEstimateState oracle M x0 k)
        (oracle.observe (estimateQuery M x0 k
          (sourceEstimateState oracle M x0 k))) := rfl
end V7.Stage1E03
