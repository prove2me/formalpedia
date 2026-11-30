-- Prove2me | solution 1 for GlobalTheory.T.side_term_convergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:14.851135+00:00
-- url     : https://prove2.me/submissions/9af7df9f-65d6-4a39-9722-ede2f2e5f42b

import Mathlib
import Definitions.hex_2a.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermConvergence
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_66.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermConvergenceStatement
import Theorems.hex_77.hex_d1.Thm_GlobalTheory_CompanionTheory_RgEisSide_sideConv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : EpConv → TestSph → Lines → Term → SideConv := by
  first | exact @GlobalTheory.CompanionTheory.RgEisSide.sideConv | exact GlobalTheory.CompanionTheory.RgEisSide.sideConv | (intros; apply GlobalTheory.CompanionTheory.RgEisSide.sideConv <;> assumption)
end _root_.GlobalTheory.T
