-- Prove2me | solution 2 for D1Bound5.PairGraphPrepared45.indexed_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:14.806473+00:00
-- url     : https://prove2.me/submissions/fd9c7003-dec3-4399-bdbf-3c123135f760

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
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_2b.hex_5e.Def_D1Bound5_PairClosureIndexedWitness_Definitions
import Definitions.hex_8d.hex_ac.Def_D1Bound5_SmallPairGraphData45_Definitions_001
import Definitions.hex_8f.hex_47.Def_D1Bound5_SmallPairGraphData45_Definitions_002
import Definitions.hex_7d.hex_04.Def_D1Bound5_SmallPairGraphData45_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
open QuadInt
open PairGraphPrepared45
theorem solution :
    pairClosureIndexedWitnessBool smallPairA_45 smallPairB_45 anchorRoot
      (10^1100) smallPairClosure_45 witnesses destinations = true := by
  first | rfl | decide
