-- Prove2me | solution 2 for DeletionCode.DecoderExamples.checked_write_rejects_conflict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:48:39.099791+00:00
-- url     : https://prove2.me/submissions/293266b2-0b88-4c84-8ee4-f2e84cc2c052

import Definitions.hex_e3.hex_30.Def_DeletionCode_ConcreteFill
import Definitions.hex_1e.hex_41.Def_DeletionCode_ConcreteStart
import Mathlib.Data.List.OfFn
import Definitions.hex_5e.hex_1c.Def_DeletionCode_DecoderExamples
set_option autoImplicit true
open DeletionCode DeletionCode.DecoderExamples
open Windows PartialWords
theorem solution :
    (writeBits (putBits empty 0 (fun _ : Fin 1 => false)) 5 0
      (fun _ : Fin 1 => true)).isNone = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
