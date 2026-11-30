-- Prove2me | solution 1 for D1Bound5.oneSmallFourth_28_growth
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:45:39.135084+00:00
-- url     : https://prove2.me/submissions/af8ee6e3-9d39-43d2-9d6c-c801e72237c2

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
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_1e.hex_0c.Def_D1Bound5_OneSmallDisks_Definitions
import Definitions.hex_90.hex_c1.Def_D1Bound5_OneSmallFourthData4_Definitions
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002
import Theorems.hex_93.hex_34.Thm_D1Bound5_oneSmallDisk_300_1_1_eq
import Theorems.hex_3e.hex_3f.Thm_D1Bound5_oneSmallFourthGrowth_of_checked
import Theorems.hex_cb.hex_0d.Thm_D1Bound5_oneSmallFourth_28_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000


































theorem _root_.solution (z : QuadInt 1 1)
    (hz : z.norm < oneSmallTripleCutoff_28)
    (ha : ∃ q, q*q = oneSmallPairA_21*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_21*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_28*z+1) :
    z.norm ≤ 4*oneSmallPairB_21.norm*oneSmallTripleS_28.norm := by
  apply oneSmallFourthGrowth_of_checked (by decide)
    oneSmallPairA_21 oneSmallPairB_21 oneSmallTripleS_28
    (by decide) (by decide) oneSmallTripleCutoff_28 (by decide)
    oneSmallDisk_300_1_1 ?_ oneSmallFourth_28_checked z hz ha hb hs
  intro q hq; rw [oneSmallDisk_300_1_1_eq, List.mem_toFinset] at hq; exact hq






















end D1Bound5
end
