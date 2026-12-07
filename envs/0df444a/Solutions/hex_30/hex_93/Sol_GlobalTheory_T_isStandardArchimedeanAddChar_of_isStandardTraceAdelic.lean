-- Prove2me | solution 1 for GlobalTheory.T.isStandardArchimedeanAddChar_of_isStandardTraceAdelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:16:04.063546+00:00
-- url     : https://prove2.me/submissions/a650a373-8ad2-414c-b32f-fd4638fc1473

import Mathlib
import Definitions.hex_79.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStandardArchimedeanAddCharOfIsStandardTraceAde
import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_78.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStandardArchimedeanAddCharOfIsStandardTraceAdeStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_22.hex_77.Thm_GlobalTheory_WeilL2Words_StdArch_isStdInf_of_isStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ → GlobalTheory.WeilL2Words.IsStdInf F ψ := by
  first | exact @GlobalTheory.WeilL2Words.StdArch.isStdInf_of_isStd | exact GlobalTheory.WeilL2Words.StdArch.isStdInf_of_isStd | (intros; apply GlobalTheory.WeilL2Words.StdArch.isStdInf_of_isStd <;> assumption)
end _root_.GlobalTheory.T
