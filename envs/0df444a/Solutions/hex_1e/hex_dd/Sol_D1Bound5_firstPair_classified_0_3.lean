-- Prove2me | solution 1 for D1Bound5.firstPair_classified_0_3
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:24:17.425985+00:00
-- url     : https://prove2.me/submissions/94768676-2e58-4ee3-9a25-ae44b78f53eb

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_b2.hex_1a.Def_D1Bound5_FirstPairData_Definitions
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions
import Theorems.hex_7b.hex_66.Thm_D1Bound5_firstPairClassified_of_checked
import Theorems.hex_7e.hex_cb.Thm_D1Bound5_firstPair_0_3_checked
import Theorems.hex_19.hex_ac.Thm_D1Bound5_smallDisk_0_3_eq

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000























































































theorem _root_.solution
    (a b : QuadInt 0 3) (hnorm : FirstPairNorms a b) (hroot : ∃ q, q*q = a*b+1) :
    (a = 1 ∧ b = 3) ∨ (a = -1 ∧ b = -3) ∨ firstPairCoordinates a b ∈ firstPairTable 0 3 := by
  apply firstPairClassified_of_checked (by decide) smallDisk_0_3 smallDisk_0_3
    (firstPairTable 0 3) ?_ ?_ firstPair_0_3_checked a b hnorm hroot
  all_goals intro q hq; rw [smallDisk_0_3_eq, List.mem_toFinset] at hq; exact hq























































end D1Bound5
end
