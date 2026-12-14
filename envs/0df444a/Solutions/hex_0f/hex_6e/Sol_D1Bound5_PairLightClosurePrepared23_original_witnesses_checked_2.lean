-- Prove2me | solution 2 for D1Bound5.PairLightClosurePrepared23.original_witnesses_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:42.546584+00:00
-- url     : https://prove2.me/submissions/7134a6a5-1055-4dce-9f87-342ae1c13e96

import Init
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_6b.hex_fc.Def_D1Bound5_SmallPairGraphInputs23_Definitions_001
import Definitions.hex_7c.hex_19.Def_D1Bound5_SmallPairGraphInputs23_Definitions_002
import Definitions.hex_53.hex_8d.Def_D1Bound5_SmallPairGraphWitnessData23_Definitions_001
import Definitions.hex_97.hex_12.Def_D1Bound5_SmallPairGraphWitnessData23_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairIndexedWitnessesCheckedBool smallPairA_23 smallPairB_23 PairGraphPrepared23.anchorRoot
      (10^1100) smallPairClosure_23 PairGraphPrepared23.witnesses PairGraphPrepared23.destinations = true := by
  first | rfl | decide
