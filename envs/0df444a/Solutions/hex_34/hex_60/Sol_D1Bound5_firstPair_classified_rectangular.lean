-- Prove2me | solution 1 for D1Bound5.firstPair_classified_rectangular
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-23T23:48:09.029375+00:00
-- url     : https://prove2.me/submissions/888bc07b-480f-42f6-b2aa-241298d3ca4f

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
import Definitions.hex_b2.hex_1a.Def_D1Bound5_FirstPairData_Definitions
import Definitions.hex_49.hex_02.Def_D1Bound5_OneSmallFiniteCheck_Definitions
import Theorems.hex_a5.hex_87.Thm_D1Bound5_firstPair_classified_0_1
import Theorems.hex_cd.hex_0d.Thm_D1Bound5_firstPair_classified_0_2
import Theorems.hex_1e.hex_dd.Thm_D1Bound5_firstPair_classified_0_3
import Theorems.hex_7f.hex_8b.Thm_D1Bound5_firstPair_classified_0_4
import Theorems.hex_2e.hex_4f.Thm_D1Bound5_firstPair_classified_0_5
import Theorems.hex_a0.hex_0c.Thm_D1Bound5_firstPair_classified_0_6
import Theorems.hex_14.hex_ee.Thm_D1Bound5_firstPair_classified_0_7
import Theorems.hex_79.hex_81.Thm_D1Bound5_firstPair_classified_0_8
import Theorems.hex_5b.hex_29.Thm_D1Bound5_firstPair_classified_1_1
import Theorems.hex_6c.hex_9f.Thm_D1Bound5_firstPair_classified_1_2
import Theorems.hex_09.hex_10.Thm_D1Bound5_firstPair_classified_1_3
import Theorems.hex_5f.hex_f2.Thm_D1Bound5_firstPair_classified_1_4
import Theorems.hex_76.hex_55.Thm_D1Bound5_firstPair_classified_1_5
import Theorems.hex_26.hex_7a.Thm_D1Bound5_firstPair_classified_1_6
import Theorems.hex_e5.hex_f1.Thm_D1Bound5_firstPair_classified_1_7
import Theorems.hex_a8.hex_6a.Thm_D1Bound5_firstPair_classified_1_8

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000













































































































































theorem _root_.solution {tau nu : ℤ}
    (htau : tau = 0 ∨ tau = 1) (hlo : 1 ≤ nu) (hhi : nu ≤ 8)
    (a b : QuadInt tau nu) (hnorm : FirstPairNorms a b) (hroot : ∃ q, q*q = a*b+1) :
    (a = 1 ∧ b = 3) ∨ (a = -1 ∧ b = -3) ∨ firstPairCoordinates a b ∈ firstPairTable tau nu := by
  rcases htau with rfl | rfl
  · interval_cases nu
    · exact firstPair_classified_0_1 a b hnorm hroot
    · exact firstPair_classified_0_2 a b hnorm hroot
    · exact firstPair_classified_0_3 a b hnorm hroot
    · exact firstPair_classified_0_4 a b hnorm hroot
    · exact firstPair_classified_0_5 a b hnorm hroot
    · exact firstPair_classified_0_6 a b hnorm hroot
    · exact firstPair_classified_0_7 a b hnorm hroot
    · exact firstPair_classified_0_8 a b hnorm hroot
  · interval_cases nu
    · exact firstPair_classified_1_1 a b hnorm hroot
    · exact firstPair_classified_1_2 a b hnorm hroot
    · exact firstPair_classified_1_3 a b hnorm hroot
    · exact firstPair_classified_1_4 a b hnorm hroot
    · exact firstPair_classified_1_5 a b hnorm hroot
    · exact firstPair_classified_1_6 a b hnorm hroot
    · exact firstPair_classified_1_7 a b hnorm hroot
    · exact firstPair_classified_1_8 a b hnorm hroot

end D1Bound5
end
