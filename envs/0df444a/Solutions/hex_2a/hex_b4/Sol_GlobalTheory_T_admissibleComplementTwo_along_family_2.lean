-- Prove2me | solution 2 for GlobalTheory.T.admissibleComplementTwo_along_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:40:28.285251+00:00
-- url     : https://prove2.me/submissions/392c4383-e1e2-4744-a263-4d97bc65102a

import Mathlib
import Definitions.hex_dc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleComplementTwoAlongFamily
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_37.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleComplementTwoAlongFamilyStatement
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_familySecondComplementInputs_of_tuSize_of_dGamSize


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → TuSize Fm → DGamSize Fm → Formalism.MainNotions.WeightDegreeSizes.FamilySecondComplementInputs Fm := by
  first | exact @GlobalTheory.familySecondComplementInputs_of_tuSize_of_dGamSize | exact GlobalTheory.familySecondComplementInputs_of_tuSize_of_dGamSize | (intros; apply GlobalTheory.familySecondComplementInputs_of_tuSize_of_dGamSize <;> assumption)
end _root_.GlobalTheory.T
