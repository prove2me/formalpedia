-- Prove2me | solution 1 for D1Bound5.PairGraphPrepared37.indexed_chunk08_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:00:22.586998+00:00
-- url     : https://prove2.me/submissions/5d93f3ae-c10d-44ef-ac70-a8448be64c98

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
import Definitions.hex_b4.hex_cf.Def_D1Bound5_SmallPairGraphInputs37_Definitions_001
import Definitions.hex_2d.hex_10.Def_D1Bound5_SmallPairGraphInputs37_Definitions_002
import Definitions.hex_e1.hex_0c.Def_D1Bound5_SmallPairGraphWitnessData37_Definitions_001
import Definitions.hex_7f.hex_dc.Def_D1Bound5_SmallPairGraphWitnessData37_Definitions_003

section
namespace D1Bound5.PairGraphPrepared37
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Full original vertex list and both signs; only aligned row lists are sliced. -/
theorem _root_.solution :
    pairIndexedWitnessesPrefixBool smallPairA_37 smallPairB_37 anchorRoot
      (10^1100) smallPairClosure_37 64
      (witnesses.drop 512) (destinations.drop 512) = true := by
  decide +kernel

end D1Bound5.PairGraphPrepared37
end
