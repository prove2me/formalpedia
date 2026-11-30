-- Prove2me | solution 1 for D1Bound5.smallTriple_classified_0_8
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:49:42.925364+00:00
-- url     : https://prove2.me/submissions/ad827ffa-5270-46a4-bdd2-888540dc0dfb

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_9d.hex_7d.Def_D1Bound5_DiskEnumeration_Definitions
import Definitions.hex_59.hex_49.Def_D1Bound5_IsD1Tuple
import Definitions.hex_b8.hex_32.Def_D1Bound5_SmallQuadrupleData_Definitions
import Definitions.hex_af.hex_20.Def_D1Bound5_SmallTripleCheck_Definitions
import Definitions.hex_36.hex_bc.Def_D1Bound5_SmallTripleData_Definitions
import Theorems.hex_ad.hex_21.Thm_D1Bound5_smallDisk_0_8_eq
import Theorems.hex_25.hex_dc.Thm_D1Bound5_smallTripleClassified_of_explicit_list
import Theorems.hex_67.hex_9e.Thm_D1Bound5_smallTriples_0_8_checked

section
namespace D1Bound5
open QuadInt
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
























































theorem _root_.solution
    (t : Fin 3 → QuadInt 0 8) (ht : IsD1Tuple t)
    (hnorm : ∀ i, (t i).norm ≤ 8) :
    tripleCoordinates (t 0) (t 1) (t 2) ∈ smallTripleTable 0 8 := by
  apply smallTripleClassified_of_explicit_list (by decide) smallDisk_0_8
    (smallTripleTable 0 8) ?_ smallTriples_0_8_checked t ht hnorm
  intro z hz
  rw [smallDisk_0_8_eq, List.mem_toFinset] at hz
  exact hz



































end D1Bound5
end
