-- Prove2me | solution 1 for D1Bound5.PairGraphPrepared26.indexed_chunk128_09_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:10:15.131841+00:00
-- url     : https://prove2.me/submissions/c29dd9af-747e-49eb-a7c9-3372102fff7f

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_7c.hex_dc.Def_D1Bound5_PairClosureIndexedChunks_Definitions
import Definitions.hex_94.hex_eb.Def_D1Bound5_PairClosureWitness_Definitions
import Definitions.hex_1c.hex_e2.Def_D1Bound5_SmallPairGraphInputs26_Definitions_001
import Definitions.hex_d9.hex_5b.Def_D1Bound5_SmallPairGraphInputs26_Definitions_002
import Definitions.hex_08.hex_53.Def_D1Bound5_SmallPairGraphWitnessData26_Definitions_001
import Definitions.hex_0d.hex_41.Def_D1Bound5_SmallPairGraphWitnessData26_Definitions_003

section
namespace D1Bound5.PairGraphPrepared26
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both mutation signs and original global destination indices are preserved. -/
theorem _root_.solution :
    pairIndexedWitnessesPrefixBool smallPairA_26 smallPairB_26 anchorRoot
      (10^1100) smallPairClosure_26 128
      (witnesses.drop 1152) (destinations.drop 1152) = true := by
  decide +kernel

end D1Bound5.PairGraphPrepared26
end
