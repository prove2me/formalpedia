-- Prove2me | solution 1 for GlobalTheory.DecTransport.decLow_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:33.260583+00:00
-- url     : https://prove2.me/submissions/b26b3ceb-6b15-4e2a-b576-677a2a4a5831

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_f8.hex_8f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_KFinDecayOfDecInf
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecayInputsOfDecAll
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PtBoundAndFarBoundAndDecGap
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_f9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndKFinDecayOfGapOfDecAll
import Theorems.hex_8a.hex_b3.Thm_GlobalTheory_DecTransport_decLow_of_decGap
import Theorems.hex_18.hex_15.Thm_GlobalTheory_Deep_ptBound_and_farBound_and_decGap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecTransport
namespace GlobalTheory.DecTransport
theorem _root_.solution : Formalism.FourierDecayAlt.ThreeDimData.DecLow :=
  decLow_of_decGap GlobalTheory.Deep.ptBound_and_farBound_and_decGap.2.2
end GlobalTheory.DecTransport
