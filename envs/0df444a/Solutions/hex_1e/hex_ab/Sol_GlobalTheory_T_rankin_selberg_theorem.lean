-- Prove2me | solution 1 for GlobalTheory.T.rankin_selberg_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:53.836763+00:00
-- url     : https://prove2.me/submissions/61e8e660-2143-4798-ba08-71314a92ae9b

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergTheorem
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergTheoremStatement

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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.F0 → Ad3.R.F1 → Ad3.R.F7 → Ad3.R.X1 → Ad3.RS := by
  first | exact @GlobalTheory.CompanionTheory.RankinSelbergTop.rs_of | exact GlobalTheory.CompanionTheory.RankinSelbergTop.rs_of | (intros; apply GlobalTheory.CompanionTheory.RankinSelbergTop.rs_of <;> assumption)
end _root_.GlobalTheory.T
