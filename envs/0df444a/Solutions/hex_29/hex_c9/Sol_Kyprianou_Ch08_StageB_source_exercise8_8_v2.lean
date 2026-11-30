-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_exercise8_8_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T12:21:45.88134+00:00
-- url     : https://prove2.me/submissions/e7485a6b-5a45-484e-80aa-63b71415b488
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_ce.hex_bb.Thm_Kyprianou_Ch08_StageB_part_exercise8_8_i_v2
import Theorems.hex_c8.hex_d3.Thm_Kyprianou_Ch08_StageB_part_exercise8_8_ii_v2
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

set_option autoImplicit false
open Kyprianou.Ch08.StageB

theorem solution : sourceCertificate_exercise8_8 := by
  exact ⟨
    Kyprianou.Ch08.StageB.part_exercise8_8_i_v2,
    Kyprianou.Ch08.StageB.part_exercise8_8_ii_v2
  ⟩
