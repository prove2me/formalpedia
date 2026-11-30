-- Prove2me | solution 1 for D1Bound5.oneSmallFourth_5_growth
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:43:34.426988+00:00
-- url     : https://prove2.me/submissions/cfc8e959-cda3-4076-b37c-f691ce077e16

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
import Definitions.hex_7a.hex_5f.Def_D1Bound5_OneSmallFourthData1_Definitions
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001
import Theorems.hex_a6.hex_c4.Thm_D1Bound5_oneSmallDisk_300_0_1_eq
import Theorems.hex_3e.hex_3f.Thm_D1Bound5_oneSmallFourthGrowth_of_checked
import Theorems.hex_33.hex_59.Thm_D1Bound5_oneSmallFourth_5_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000









































theorem _root_.solution (z : QuadInt 0 1)
    (hz : z.norm < oneSmallTripleCutoff_5)
    (ha : ∃ q, q*q = oneSmallPairA_2*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_2*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_5*z+1) :
    z.norm ≤ 4*oneSmallPairB_2.norm*oneSmallTripleS_5.norm := by
  apply oneSmallFourthGrowth_of_checked (by decide)
    oneSmallPairA_2 oneSmallPairB_2 oneSmallTripleS_5
    (by decide) (by decide) oneSmallTripleCutoff_5 (by decide)
    oneSmallDisk_300_0_1 ?_ oneSmallFourth_5_checked z hz ha hb hs
  intro q hq; rw [oneSmallDisk_300_0_1_eq, List.mem_toFinset] at hq; exact hq















end D1Bound5
end
