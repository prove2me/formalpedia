-- Prove2me | solution 1 for GlobalTheory.T.rational_finite_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:01:41.102077+00:00
-- url     : https://prove2.me/submissions/3adcd295-527f-4217-80ab-fd71adc0de3e

import Mathlib
import Definitions.hex_5f.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalFinitePlaces
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_fc.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalFinitePlacesStatement
import Theorems.hex_c8.hex_e9.Thm_GlobalTheory_CompanionTheory_RatFinG_ratFin
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.Fin.RatFin := by
  first | exact @GlobalTheory.CompanionTheory.RatFinG.ratFin | exact GlobalTheory.CompanionTheory.RatFinG.ratFin | (intros; apply GlobalTheory.CompanionTheory.RatFinG.ratFin <;> assumption)
end _root_.GlobalTheory.T
