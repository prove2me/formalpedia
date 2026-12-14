-- Prove2me | solution 2 for D1Bound5.PairLightClosurePrepared28.original_witnesses_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:50:42.507412+00:00
-- url     : https://prove2.me/submissions/fea32292-b5d5-41b3-88af-3c319dfeb824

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
import Definitions.hex_58.hex_d3.Def_D1Bound5_SmallPairGraphInputs28_Definitions_001
import Definitions.hex_df.hex_8b.Def_D1Bound5_SmallPairGraphInputs28_Definitions_002
import Definitions.hex_ed.hex_c7.Def_D1Bound5_SmallPairGraphWitnessData28_Definitions_001
import Definitions.hex_2d.hex_b8.Def_D1Bound5_SmallPairGraphWitnessData28_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairIndexedWitnessesCheckedBool smallPairA_28 smallPairB_28 PairGraphPrepared28.anchorRoot
      (10^1100) smallPairClosure_28 PairGraphPrepared28.witnesses PairGraphPrepared28.destinations = true := by
  first | rfl | decide
