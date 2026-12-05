-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_exercise8_11_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:08:41.807941+00:00
-- url     : https://prove2.me/submissions/f971740b-1372-47c1-ad86-c71385651ec7

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Theorems.hex_10.hex_56.Thm_Kyprianou_Ch08_StageB_part_exercise8_11_i_v2
import Theorems.hex_e0.hex_0a.Thm_Kyprianou_Ch08_StageB_part_exercise8_11_ii_v2
import Theorems.hex_0b.hex_b5.Thm_Kyprianou_Ch08_StageB_part_exercise8_11_iii_v3

open Kyprianou.Ch08.StageB
set_option autoImplicit false

theorem solution : sourceCertificate_exercise8_11_v3 :=
  ⟨part_exercise8_11_i_v2, part_exercise8_11_ii_v2, part_exercise8_11_iii_v3⟩
