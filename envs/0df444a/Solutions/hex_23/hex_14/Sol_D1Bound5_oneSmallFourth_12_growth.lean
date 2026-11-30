-- Prove2me | solution 1 for D1Bound5.oneSmallFourth_12_growth
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:43:17.374798+00:00
-- url     : https://prove2.me/submissions/d968cf18-4871-4302-87e9-43502410c5f0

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
import Definitions.hex_18.hex_00.Def_D1Bound5_OneSmallFourthData2_Definitions
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001
import Theorems.hex_61.hex_6c.Thm_D1Bound5_oneSmallDisk_300_0_2_eq
import Theorems.hex_3e.hex_3f.Thm_D1Bound5_oneSmallFourthGrowth_of_checked
import Theorems.hex_b1.hex_1c.Thm_D1Bound5_oneSmallFourth_12_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000


































theorem _root_.solution (z : QuadInt 0 2)
    (hz : z.norm < oneSmallTripleCutoff_12)
    (ha : ∃ q, q*q = oneSmallPairA_7*z+1)
    (hb : ∃ q, q*q = oneSmallPairB_7*z+1)
    (hs : ∃ q, q*q = oneSmallTripleS_12*z+1) :
    z.norm ≤ 4*oneSmallPairB_7.norm*oneSmallTripleS_12.norm := by
  apply oneSmallFourthGrowth_of_checked (by decide)
    oneSmallPairA_7 oneSmallPairB_7 oneSmallTripleS_12
    (by decide) (by decide) oneSmallTripleCutoff_12 (by decide)
    oneSmallDisk_300_0_2 ?_ oneSmallFourth_12_checked z hz ha hb hs
  intro q hq; rw [oneSmallDisk_300_0_2_eq, List.mem_toFinset] at hq; exact hq






















end D1Bound5
end
