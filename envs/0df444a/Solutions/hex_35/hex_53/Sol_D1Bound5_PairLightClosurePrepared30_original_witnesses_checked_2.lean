-- Prove2me | solution 2 for D1Bound5.PairLightClosurePrepared30.original_witnesses_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:42.552189+00:00
-- url     : https://prove2.me/submissions/6ccb05c6-4b20-49be-b977-1faa04877414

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
import Definitions.hex_61.hex_38.Def_D1Bound5_SmallPairGraphInputs30_Definitions_001
import Definitions.hex_3a.hex_df.Def_D1Bound5_SmallPairGraphInputs30_Definitions_002
import Definitions.hex_16.hex_c8.Def_D1Bound5_SmallPairGraphWitnessData30_Definitions_001
import Definitions.hex_b5.hex_c0.Def_D1Bound5_SmallPairGraphWitnessData30_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairIndexedWitnessesCheckedBool smallPairA_30 smallPairB_30 PairGraphPrepared30.anchorRoot
      (10^1100) smallPairClosure_30 PairGraphPrepared30.witnesses PairGraphPrepared30.destinations = true := by
  first | rfl | decide
