-- Prove2me | solution 1 for Formalism.MainNotions.ChoiceOfModulusAndDiscriminant.Adm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:09:18.4347+00:00
-- url     : https://prove2.me/submissions/34de0573-68cf-463c-948f-3a3351e4d046

import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Theorems.hex_10.hex_dc.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_subgroup_admissible_holds
import Theorems.hex_00.hex_a7.Thm_Formalism_MainNotions_RadialRules_subgroup_admissible_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable {CB Co Cd Cs Cg₁ Cg₂ c C₁ : ℝ}
namespace Formalism.MainNotions
namespace ChoiceOfModulusAndDiscriminant
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hB : PX.lemmaB CB) (hL : PX.ClassicalAnalysisAndRepresentationTheorems) : ChoiceOfModulusAndDiscriminant.admitted D CB :=
  ⟨hB.1, hB.2.1, ChoiceOfModulusAndDiscriminant.subgroup_admissible_holds D, hL.qAnti, hL.qBranch, hL.qWigner, hB.2.2.1⟩
end ChoiceOfModulusAndDiscriminant
end Formalism.MainNotions
