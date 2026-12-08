-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.main_10_repaired_v8
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T12:44:55.58609+00:00
-- url     : https://prove2.me/submissions/33bf04b6-d859-4269-a7c5-4bc670117e62

import Definitions.hex_30.hex_66.Def_Kyprianou_Ch10_Round15Align
import Definitions.hex_77.hex_f6.Def_Kyprianou_Ch10_Round18Align
import Definitions.hex_f8.hex_8e.Def_Kyprianou_Ch10_Round19
import Definitions.hex_15.hex_21.Def_Kyprianou_Ch10_Round25
import Theorems.hex_a6.hex_64.Thm_Kyprianou_Ch10_Round6_child_certtheorem10_1_conservative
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
import Theorems.hex_89.hex_af.Thm_Kyprianou_Ch10_Exercise103Repair_full_exercise_10_3

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10

/-- The repaired Chapter 10 main theorem, eighth revision. The sixteen obligations are each
    imported as a platform theorem; the parent auto-resolves when every child is proved. The
    sixteenth obligation is the repaired Exercise 10.3, the card
    Kyprianou.Ch10.Exercise103Repair.full_exercise_10_3, which is the same term as the pinned
    interface Kyprianou.Ch10.Round25.certExercise10_3_v2. -/
theorem solution : Kyprianou.Ch10.Round25.chapterTenMainResultsRepairedV8 := by
  refine ⟨
    Kyprianou.Ch10.Round6.child_certtheorem10_1_conservative,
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
    Kyprianou.Ch10.Exercise103Repair.full_exercise_10_3⟩
