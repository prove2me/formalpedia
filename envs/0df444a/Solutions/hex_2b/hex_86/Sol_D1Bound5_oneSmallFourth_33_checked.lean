-- Prove2me | solution 1 for D1Bound5.oneSmallFourth_33_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:38:52.392102+00:00
-- url     : https://prove2.me/submissions/6ce48992-7f00-4e06-b4d5-1812b63c4e63

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_1e.hex_0c.Def_D1Bound5_OneSmallDisks_Definitions
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Definitions.hex_1c.hex_a0.Def_D1Bound5_OneSmallFourthData5_Definitions
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000











theorem _root_.solution :
    oneSmallFourthGrowthBool oneSmallPairA_24 oneSmallPairB_24 oneSmallTripleS_33
      oneSmallTripleCutoff_33 oneSmallDisk_300_1_1 = true := by
  decide +kernel













































end D1Bound5
end
