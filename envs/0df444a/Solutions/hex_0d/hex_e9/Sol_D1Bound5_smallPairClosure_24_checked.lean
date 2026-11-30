-- Prove2me | solution 1 for D1Bound5.smallPairClosure_24_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:26:09.016207+00:00
-- url     : https://prove2.me/submissions/0dc914ec-c5fc-48df-aa44-9c8b95c339c9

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
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Definitions.hex_31.hex_8f.Def_D1Bound5_SmallPairGraphInputs24_Definitions_001
import Definitions.hex_18.hex_a2.Def_D1Bound5_SmallPairGraphInputs24_Definitions_002
import Definitions.hex_ef.hex_2f.Def_D1Bound5_SmallPairGraphWitnessData24_Definitions_001
import Definitions.hex_3b.hex_06.Def_D1Bound5_SmallPairGraphWitnessData24_Definitions_003
import Theorems.hex_2d.hex_41.Thm_D1Bound5_PairGraphPrepared24_indexed_checked
import Theorems.hex_72.hex_ad.Thm_D1Bound5_pairClosureBool_of_indexed_witness_checked

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared24



theorem _root_.solution :
    pairClosureBool smallPairA_24 smallPairB_24
      (10^1100) smallPairClosure_24 = true :=
  pairClosureBool_of_indexed_witness_checked (by decide) smallPairA_24 smallPairB_24 anchorRoot
    (10^1100) smallPairClosure_24 witnesses destinations PairGraphPrepared24.indexed_checked

end D1Bound5
end
