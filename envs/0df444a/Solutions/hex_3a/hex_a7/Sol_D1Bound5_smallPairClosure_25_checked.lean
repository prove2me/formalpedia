-- Prove2me | solution 1 for D1Bound5.smallPairClosure_25_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:11:19.336236+00:00
-- url     : https://prove2.me/submissions/1df95763-918f-452c-aacd-455ece9c03a5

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
import Definitions.hex_fd.hex_7a.Def_D1Bound5_SmallPairGraphInputs25_Definitions_001
import Definitions.hex_25.hex_89.Def_D1Bound5_SmallPairGraphInputs25_Definitions_002
import Definitions.hex_e1.hex_5f.Def_D1Bound5_SmallPairGraphWitnessData25_Definitions_001
import Definitions.hex_60.hex_49.Def_D1Bound5_SmallPairGraphWitnessData25_Definitions_003
import Theorems.hex_94.hex_5b.Thm_D1Bound5_PairGraphPrepared25_indexed_checked
import Theorems.hex_72.hex_ad.Thm_D1Bound5_pairClosureBool_of_indexed_witness_checked

section
namespace D1Bound5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PairGraphPrepared25



theorem _root_.solution :
    pairClosureBool smallPairA_25 smallPairB_25
      (10^1100) smallPairClosure_25 = true :=
  pairClosureBool_of_indexed_witness_checked (by decide) smallPairA_25 smallPairB_25 anchorRoot
    (10^1100) smallPairClosure_25 witnesses destinations PairGraphPrepared25.indexed_checked

end D1Bound5
end
