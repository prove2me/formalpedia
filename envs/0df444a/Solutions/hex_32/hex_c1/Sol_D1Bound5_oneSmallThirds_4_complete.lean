-- Prove2me | solution 1 for D1Bound5.oneSmallThirds_4_complete
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:46:03.005052+00:00
-- url     : https://prove2.me/submissions/d4e85f7e-0c0f-40e5-b4b7-37263525ef35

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
import Definitions.hex_94.hex_77.Def_D1Bound5_OneSmallThirdData_Definitions_001
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Theorems.hex_19.hex_4c.Thm_D1Bound5_oneSmallDisk_224_0_1_eq
import Theorems.hex_0d.hex_e6.Thm_D1Bound5_oneSmallThirdCovered_of_checked
import Theorems.hex_22.hex_fd.Thm_D1Bound5_oneSmallThirds_4_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000







































theorem _root_.solution (s : QuadInt 0 1) (hbound : s.norm ≤ 224)
    (horder : oneSmallPairB_4.norm ≤ s.norm)
    (ha : s ≠ oneSmallPairA_4) (hb : s ≠ oneSmallPairB_4)
    (hpair : PairExtension oneSmallPairA_4 oneSmallPairB_4 s) : s ∈ oneSmallThirds_4 := by
  apply oneSmallThirdCovered_of_checked (by decide) oneSmallPairA_4 oneSmallPairB_4
    oneSmallDisk_224_0_1 oneSmallThirds_4 ?_ oneSmallThirds_4_checked s hbound horder ha hb hpair
  intro q hq; rw [oneSmallDisk_224_0_1_eq, List.mem_toFinset] at hq; exact hq

























































































































































































































































































end D1Bound5
end
