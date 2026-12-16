-- Prove2me | solution 1 for GlobalTheory.T.harishChandraFinitenessTotallyComplexGL_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:09:34.628699+00:00
-- url     : https://prove2.me/submissions/b47fd932-3e79-45be-bf1e-bd74ca8a51f1

import Mathlib
import Definitions.hex_e8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessTotallyComplexGLProof
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_80.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessTotallyComplexGLProofStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e9.hex_5f.Thm_GlobalTheory_HCFGL_coreFiniteGL
import Theorems.hex_21.hex_5f.Thm_GlobalTheory_HCFGL_finiteDimensional_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.HCF.CoreFiniteGL := by
  first | exact @GlobalTheory.HCFGL.coreFiniteGL | exact GlobalTheory.HCFGL.coreFiniteGL | (intros; apply GlobalTheory.HCFGL.coreFiniteGL <;> assumption) | exact @GlobalTheory.HCFGL.finiteDimensional_single | exact GlobalTheory.HCFGL.finiteDimensional_single | (intros; apply GlobalTheory.HCFGL.finiteDimensional_single <;> assumption)
end _root_.GlobalTheory.T
