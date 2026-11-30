-- Prove2me | solution 1 for GlobalTheory.T.kernel_row_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:57:13.635403+00:00
-- url     : https://prove2.me/submissions/165997e4-0bcb-4f78-a33f-abf7f0a271d7

import Mathlib
import Definitions.hex_b6.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowSupport
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_18.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowSupportStatement
import Theorems.hex_25.hex_fd.Thm_GlobalTheory_CompanionTheory_KerFc_supportRow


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
theorem _root_.solution : GlobalTheory.CompanionTheory.KerFc.SupportRow := by
  first | exact @GlobalTheory.CompanionTheory.KerFc.supportRow | exact GlobalTheory.CompanionTheory.KerFc.supportRow | (intros; apply GlobalTheory.CompanionTheory.KerFc.supportRow <;> assumption)
end _root_.GlobalTheory.T
