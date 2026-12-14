-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared31.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:15.98287+00:00
-- url     : https://prove2.me/submissions/f76ff138-5b8d-4dda-9fc8-eadee660bc8e

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_66.hex_bc.Def_D1Bound5_SmallPairGraphInputs31_Definitions
import Definitions.hex_b1.hex_5a.Def_D1Bound5_SmallPairGraphWitnessData31_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open PairGraphPrepared31
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_31 smallPairB_31 anchorRoot
      (10^1100) smallPairClosure_31 witnesses destinations = true := by
  first | rfl | decide
