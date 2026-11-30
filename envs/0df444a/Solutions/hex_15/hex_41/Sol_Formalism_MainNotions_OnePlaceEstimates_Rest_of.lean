-- Prove2me | solution 1 for Formalism.MainNotions.OnePlaceEstimates.Rest_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:58.782066+00:00
-- url     : https://prove2.me/submissions/06f43caf-eeb6-44f5-ba9c-b36e557110ca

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
namespace OnePlaceEstimates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Gm : HereditaryPositivity.GM) (Ss C₃ : ℝ) (hCo : 0 < Co) (hX : PX.S1 CB Co Cd Cs Cg₁ Cg₂)
    (hd : PX.decay D c C₁) (h71 : PX.LettersOnCells D CB) (hs : PX.shortGrids D Gm CB Ss C₃) (hL : PX.ClassicalAnalysisAndRepresentationTheorems) :
    OnePlaceEstimates.Rest D Gm CB Co Cd Cg₁ Cg₂ c C₁ Ss C₃ :=
  ⟨hX.lemmaB, hX.LetterIdentitiesRTT, ⟨hCo, hX.dualList⟩, hX.PlaneWaveLetterIdentities, hX.germ, h71, hs.e72, hs.e73, hs.e74, hs.sup, hL.tensorDS D,
    hL.tensorDSd D, hL.besselModel_unique, hL.kTypes D, hd, hL.capEig⟩
end OnePlaceEstimates
end Formalism.MainNotions
