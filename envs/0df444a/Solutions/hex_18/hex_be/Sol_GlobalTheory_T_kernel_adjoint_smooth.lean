-- Prove2me | solution 1 for GlobalTheory.T.kernel_adjoint_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:47.65424+00:00
-- url     : https://prove2.me/submissions/967f3937-f8e2-4eb5-8c5b-c971bd573e39

import Mathlib
import Definitions.hex_f6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelAdjointSmooth
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_b4.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelAdjointSmoothStatement
import Theorems.hex_7a.hex_c4.Thm_GlobalTheory_CompanionTheory_KerFc_adjSmooth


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
theorem _root_.solution : GlobalTheory.CompanionTheory.KerFc.AdjSmooth := by
  first | exact @GlobalTheory.CompanionTheory.KerFc.adjSmooth | exact GlobalTheory.CompanionTheory.KerFc.adjSmooth | (intros; apply GlobalTheory.CompanionTheory.KerFc.adjSmooth <;> assumption)
end _root_.GlobalTheory.T
