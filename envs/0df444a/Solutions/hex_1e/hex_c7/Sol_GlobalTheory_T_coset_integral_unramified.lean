-- Prove2me | solution 1 for GlobalTheory.T.coset_integral_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:30:07.649397+00:00
-- url     : https://prove2.me/submissions/9f0ad1c1-9b78-4302-b3f8-b135de671aeb

import Mathlib
import Definitions.hex_e6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIntegralUnramified
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIntegralUnramifiedStatement
import Theorems.hex_57.hex_33.Thm_GlobalTheory_CompanionTheory_CosetSum_integrable_iff_and_integral_eq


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.CosetInt := by
  first | exact @GlobalTheory.CompanionTheory.CosetSum.integrable_iff_and_integral_eq | exact GlobalTheory.CompanionTheory.CosetSum.integrable_iff_and_integral_eq | (intros; apply GlobalTheory.CompanionTheory.CosetSum.integrable_iff_and_integral_eq <;> assumption)
end _root_.GlobalTheory.T
