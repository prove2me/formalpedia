-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.chapterEightMain_v8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:10:28.342175+00:00
-- url     : https://prove2.me/submissions/6b399bb2-dbbf-4608-a873-45fa4c7735f9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Definitions.hex_73.hex_10.Def_Kyprianou_Ch08_GOUCompletion_v4
import Definitions.hex_90.hex_62.Def_Kyprianou_Ch08_Corrected89_Cumulative_v4
import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_67.hex_48.Def_Kyprianou_Ch08_StageCFoundation_F
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_4c.hex_c4.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Theorems.hex_d8.hex_ee.Thm_Kyprianou_Ch08_StageB_source_result8_4_v2
import Theorems.hex_f8.hex_8a.Thm_Kyprianou_Ch08_StageB_source_result8_5_v2
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_18.hex_74.Thm_Kyprianou_Ch08_StageB_source_result8_9_v3
import Theorems.hex_7d.hex_e3.Thm_Kyprianou_Ch08_StageB_source_result8_10_v2
import Theorems.hex_1f.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result8_11_v2
import Theorems.hex_c6.hex_e2.Thm_Kyprianou_Ch08_StageB_source_result8_12_v4
import Theorems.hex_dd.hex_0f.Thm_Kyprianou_Ch08_StageB_source_exercise8_1_v2
import Theorems.hex_44.hex_f0.Thm_Kyprianou_Ch08_StageB_source_exercise8_2_v2
import Theorems.hex_bd.hex_65.Thm_Kyprianou_Ch08_StageB_source_exercise8_3_v3
import Theorems.hex_f8.hex_0d.Thm_Kyprianou_Ch08_StageB_source_exercise8_4_v2
import Theorems.hex_ef.hex_92.Thm_Kyprianou_Ch08_StageB_source_exercise8_5_v3
import Theorems.hex_9a.hex_60.Thm_Kyprianou_Ch08_StageB_source_exercise8_6_v3
import Theorems.hex_b1.hex_24.Thm_Kyprianou_Ch08_StageB_source_exercise8_7_v3
import Theorems.hex_29.hex_c9.Thm_Kyprianou_Ch08_StageB_source_exercise8_8_v2
import Theorems.hex_71.hex_a7.Thm_Kyprianou_Ch08_StageB_source_exercise8_9_v3
import Theorems.hex_7a.hex_23.Thm_Kyprianou_Ch08_StageB_source_exercise8_10_v3
import Theorems.hex_15.hex_54.Thm_Kyprianou_Ch08_StageB_source_exercise8_11_v3
import Theorems.hex_75.hex_dc.Thm_Kyprianou_Ch08_StageB_source_exercise8_12_v2
set_option autoImplicit false
open Kyprianou.Ch08.StageB

theorem solution :
  sourceCertificate_result8_1 ∧
  sourceCertificate_result8_2 ∧
  sourceCertificate_result8_3 ∧
  sourceCertificate_result8_4 ∧
  sourceCertificate_result8_5 ∧
  sourceCertificate_result8_6_v3 ∧
  sourceCertificate_result8_7 ∧
  sourceCertificate_result8_8 ∧
  sourceCertificate_result8_9_v3 ∧
  sourceCertificate_result8_10 ∧
  sourceCertificate_result8_11 ∧
  sourceCertificate_result8_12_v4 ∧
  sourceCertificate_exercise8_1 ∧
  sourceCertificate_exercise8_2 ∧
  sourceCertificate_exercise8_3_v3 ∧
  sourceCertificate_exercise8_4 ∧
  sourceCertificate_exercise8_5_v3 ∧
  sourceCertificate_exercise8_6_v3 ∧
  sourceCertificate_exercise8_7_v3 ∧
  sourceCertificate_exercise8_8 ∧
  sourceCertificate_exercise8_9_v3 ∧
  sourceCertificate_exercise8_10_v3 ∧
  sourceCertificate_exercise8_11_v3 ∧
  sourceCertificate_exercise8_12 := by
  exact ⟨Kyprianou.Ch08.StageB.source_result8_1_v2,
    Kyprianou.Ch08.StageB.source_result8_2_v2,
    Kyprianou.Ch08.StageB.source_result8_3_v2,
    Kyprianou.Ch08.StageB.source_result8_4_v2,
    Kyprianou.Ch08.StageB.source_result8_5_v2,
    Kyprianou.Ch08.StageB.source_result8_6_v3,
    Kyprianou.Ch08.StageB.source_result8_7_v2,
    Kyprianou.Ch08.StageB.source_result8_8_v2,
    Kyprianou.Ch08.StageB.source_result8_9_v3,
    Kyprianou.Ch08.StageB.source_result8_10_v2,
    Kyprianou.Ch08.StageB.source_result8_11_v2,
    Kyprianou.Ch08.StageB.source_result8_12_v4,
    Kyprianou.Ch08.StageB.source_exercise8_1_v2,
    Kyprianou.Ch08.StageB.source_exercise8_2_v2,
    Kyprianou.Ch08.StageB.source_exercise8_3_v3,
    Kyprianou.Ch08.StageB.source_exercise8_4_v2,
    Kyprianou.Ch08.StageB.source_exercise8_5_v3,
    Kyprianou.Ch08.StageB.source_exercise8_6_v3,
    Kyprianou.Ch08.StageB.source_exercise8_7_v3,
    Kyprianou.Ch08.StageB.source_exercise8_8_v2,
    Kyprianou.Ch08.StageB.source_exercise8_9_v3,
    Kyprianou.Ch08.StageB.source_exercise8_10_v3,
    Kyprianou.Ch08.StageB.source_exercise8_11_v3,
    Kyprianou.Ch08.StageB.source_exercise8_12_v2⟩
