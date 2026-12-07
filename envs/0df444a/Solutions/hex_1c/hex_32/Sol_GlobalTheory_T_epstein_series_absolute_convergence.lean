-- Prove2me | solution 1 for GlobalTheory.T.epstein_series_absolute_convergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:45.078481+00:00
-- url     : https://prove2.me/submissions/e5ca3a82-f98b-4b77-be53-035ab323c3bb

import Mathlib
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_63.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergenceStatement
import Theorems.hex_60.hex_c0.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_g3a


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
theorem _root_.solution : Ad3.R.G3a := by
  first | exact @GlobalTheory.CompanionTheory.EpsteinTensorBound.g3a | exact GlobalTheory.CompanionTheory.EpsteinTensorBound.g3a | (intros; apply GlobalTheory.CompanionTheory.EpsteinTensorBound.g3a <;> assumption)
end _root_.GlobalTheory.T
