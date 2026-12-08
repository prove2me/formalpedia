-- Prove2me | solution 2 for QEC.Coding.MultiscaleDecoder.LevelTwoHistory.suffixOutput_supports
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:32:25.947183+00:00
-- url     : https://prove2.me/submissions/9cf35040-78c5-4119-a065-b79df28b13e1

import Definitions.hex_4f.hex_8b.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Assembly
import Definitions.hex_93.hex_4b.Def_QEC_Coding_FourDimensionalToricCode_Decoder_LevelTwoHistory
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.MultiscaleDecoder QEC.Coding.MultiscaleDecoder.LevelTwoHistory
universe u v
variable {n : Nat}
variable {C0 C1 C2 : LevelIndex (n + 2) → Type u}
variable [∀ i, Fintype (C0 i)] [∀ i, Fintype (C1 i)] [∀ i, Fintype (C2 i)]
theorem solution (D : BDL26DecoderData (n + 2) C0 C1 C2)
    (i : StepIndex n) (O : AssemblyStepOutput D (physicalStep i)) :
    (suffixOutput D i O).componentSupports = O.componentSupports := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
