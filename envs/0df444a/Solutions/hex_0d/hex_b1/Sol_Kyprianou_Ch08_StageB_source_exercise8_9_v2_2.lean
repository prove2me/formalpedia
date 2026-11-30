-- Prove2me | solution 2 for Kyprianou.Ch08.StageB.source_exercise8_9_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-19T23:41:45.418571+00:00
-- url     : https://prove2.me/submissions/39c55cef-76e7-4ab2-95eb-3aea1c511fa5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_61.hex_d7.Thm_Kyprianou_Ch08_StageB_part_exercise8_9_i_v2
import Theorems.hex_18.hex_f2.Thm_Kyprianou_Ch08_StageB_part_exercise8_9_ii_v2
import Theorems.hex_29.hex_50.Thm_Kyprianou_Ch08_StageB_part_exercise8_9_iii_v2
set_option autoImplicit false

open Kyprianou.Ch08.StageB

theorem solution : sourceCertificate_exercise8_9 := by
  exact ⟨part_exercise8_9_i_v2, part_exercise8_9_ii_v2, part_exercise8_9_iii_v2⟩


