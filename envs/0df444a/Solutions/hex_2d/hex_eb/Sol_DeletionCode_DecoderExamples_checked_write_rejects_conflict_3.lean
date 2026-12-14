-- Prove2me | solution 3 for DeletionCode.DecoderExamples.checked_write_rejects_conflict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:10.948746+00:00
-- url     : https://prove2.me/submissions/cde24460-a336-4189-a1c6-78043dac0240

import Definitions.hex_e3.hex_30.Def_DeletionCode_ConcreteFill
import Definitions.hex_1e.hex_41.Def_DeletionCode_ConcreteStart
import Mathlib.Data.List.OfFn
import Definitions.hex_5e.hex_1c.Def_DeletionCode_DecoderExamples
set_option autoImplicit true
open DeletionCode DeletionCode.DecoderExamples
open Windows PartialWords
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (writeBits (putBits empty 0 (fun _ : Fin 1 => false)) 5 0
      (fun _ : Fin 1 => true)).isNone = true := by
  first | rfl | decide
