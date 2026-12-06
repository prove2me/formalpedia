-- Prove2me | solution 1 for GlobalTheory.SphLineComm.atPl_mem_intAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:54:07.370049+00:00
-- url     : https://prove2.me/submissions/061fbe91-b73a-4a4e-aa83-90d94031f16c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b5.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitQuotientFiniteReps
import Theorems.hex_9d.hex_9e.Thm_GlobalTheory_SphLineComm_evI_atPl
import Theorems.hex_0e.hex_62.Thm_GlobalTheory_SphLineComm_evFin_atPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SphLineComm
theorem _root_.solution (v : Pl F) {β : Fv F v} (hβ : β ∈ v.adicCompletionIntegers F) : atPl v β ∈ intAd F := by
  refine ⟨evI_atPl v β, fun w => ?_⟩
  rw [evFin_atPl]
  by_cases hw : w = v
  · subst hw; rw [evalV_singleFin_self]; exact hβ
  · rw [evalV_singleFin_ne hw]; exact zero_mem _
end GlobalTheory.SphLineComm
