-- Prove2me | solution 1 for Formalism.MainNotions.HereditaryPositivity.Rest_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:45:47.425361+00:00
-- url     : https://prove2.me/submissions/e148598c-e853-477a-aa03-6f6ecaba9cd9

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
import Theorems.hex_8c.hex_cc.Thm_Formalism_MainNotions_RadialRuleConsequences_bessel_model_uniqueness_generic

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
namespace HereditaryPositivity
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Gm : HereditaryPositivity.GM) (Ks : ℕ) (E₀ Eg : ℝ) (hCo : 0 < Co)
    (hX : PX.S1 CB Co Cd Cs Cg₁ Cg₂) (hd : PX.decay D c C₁) (hp : PX.topPos D Gm Ks E₀ Eg)
    (hw : PX.topWave D Gm Ks E₀ Eg) (hl : PX.lowPos D Ks E₀ Eg) (hL : PX.ClassicalAnalysisAndRepresentationTheorems) :
    HereditaryPositivity.Rest D Gm CB Co Cd Cs c C₁ Ks E₀ Eg :=
  ⟨hX.lemmaB, hL.capEig, hX.t22, hX.LetterIdentitiesRTT, ⟨hCo, hX.dualList⟩, ⟨hX.PointwiseIntegrationByParts, hX.ConjugationIdentity⟩, hX.PlaneWaveLetterIdentities, hX.slicesOrb,
    hX.smooth, hp, hw, hl, hd, hL.markov, hL.herglotz, hL.poisson, hL.statPhase, RadialRuleConsequences.bessel_model_uniqueness_generic D hL.besselModel_unique⟩
end HereditaryPositivity
end Formalism.MainNotions
