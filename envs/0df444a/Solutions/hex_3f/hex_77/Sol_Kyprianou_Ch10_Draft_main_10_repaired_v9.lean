-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.main_10_repaired_v9
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T09:50:41.996145+00:00
-- url     : https://prove2.me/submissions/1466798b-af04-4cbe-86bb-ff2d72b92003

import Definitions.hex_e6.hex_6d.Def_Kyprianou_Ch10_Round30
import Theorems.hex_6b.hex_15.Thm_Kyprianou_Ch10_Draft_result_10_1
import Theorems.hex_3f.hex_5f.Thm_Kyprianou_Ch10_Round21_result_10_2_v2
import Theorems.hex_6d.hex_bb.Thm_Kyprianou_Ch10_Draft_result_10_3
import Theorems.hex_80.hex_2e.Thm_Kyprianou_Ch10_Draft_result_10_5
import Theorems.hex_1c.hex_d2.Thm_Kyprianou_Ch10_result_10_6_v2
import Theorems.hex_7b.hex_32.Thm_Kyprianou_Ch10_result_10_7_v3
import Theorems.hex_dc.hex_43.Thm_Kyprianou_Ch10_Draft_result_10_8_v3
import Theorems.hex_e9.hex_a3.Thm_Kyprianou_Ch10_result_10_9_v2
import Theorems.hex_34.hex_f6.Thm_Kyprianou_Ch10_result_10_10_v2
import Theorems.hex_5b.hex_aa.Thm_Kyprianou_Ch10_result_10_11_v2
import Theorems.hex_94.hex_01.Thm_Kyprianou_Ch10_result_10_12_v3
import Theorems.hex_05.hex_ee.Thm_Kyprianou_Ch10_Round21_result_10_13_v3
import Theorems.hex_30.hex_57.Thm_Kyprianou_Ch10_Round21_result_10_14_v3
import Theorems.hex_b2.hex_cf.Thm_Kyprianou_Ch10_Draft_exercise_10_1
import Theorems.hex_1e.hex_1b.Thm_Kyprianou_Ch10_Draft_exercise_10_2_repaired_v2
import Theorems.hex_03.hex_4d.Thm_Kyprianou_Ch10_Round30_exercise_10_3_guarded

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The ninth revision of the repaired Chapter 10 main theorem.

Slot 1 now imports the faithful certificate `certTheorem10_1` itself, proved by
the Proved card `Kyprianou.Ch10.Draft.result_10_1`; the seventh revision
imported the strictly weaker guarded sibling.  Slot 16 now imports the guarded
Exercise 10.3 of the round thirty, `Kyprianou.Ch10.Round30.exercise_10_3_guarded`,
whose four parts are the Proved cards `Draft.exercise_10_3_i`,
`Exercise103Repair.exercise_10_3_critical_regular`,
`Draft.exercise_10_3_iii_repaired` and `Draft.exercise_10_3_iv`.  The other
fourteen obligations are unchanged from the seventh revision and are discharged
by the same published cards. -/
theorem solution : Kyprianou.Ch10.Round30.chapterTenMainResultsRepairedV9 := by
  refine ⟨
    Kyprianou.Ch10.Draft.result_10_1,
    Kyprianou.Ch10.Round21.result_10_2_v2,
    Kyprianou.Ch10.Draft.result_10_3,
    Kyprianou.Ch10.Draft.result_10_5,
    Kyprianou.Ch10.result_10_6_v2,
    Kyprianou.Ch10.result_10_7_v3,
    Kyprianou.Ch10.Draft.result_10_8_v3,
    Kyprianou.Ch10.result_10_9_v2,
    Kyprianou.Ch10.result_10_10_v2,
    Kyprianou.Ch10.result_10_11_v2,
    Kyprianou.Ch10.result_10_12_v3,
    Kyprianou.Ch10.Round21.result_10_13_v3,
    Kyprianou.Ch10.Round21.result_10_14_v3,
    Kyprianou.Ch10.Draft.exercise_10_1,
    Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2,
    Kyprianou.Ch10.Round30.exercise_10_3_guarded⟩
