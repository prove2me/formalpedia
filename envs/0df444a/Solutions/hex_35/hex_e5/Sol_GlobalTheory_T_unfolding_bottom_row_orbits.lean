-- Prove2me | solution 1 for GlobalTheory.T.unfolding_bottom_row_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:41.998097+00:00
-- url     : https://prove2.me/submissions/1443f0db-8036-464e-8f30-bd33a48c72f3

import Mathlib
import Definitions.hex_15.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingBottomRowOrbits
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b9.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingBottomRowOrbitsStatement
import Theorems.hex_80.hex_4f.Thm_GlobalTheory_CompanionTheory_RSCoord_coord_exists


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
theorem _root_.solution : Ad3.R.G2a := by
  first | exact @GlobalTheory.CompanionTheory.RSCoord.coord_exists | exact GlobalTheory.CompanionTheory.RSCoord.coord_exists | (intros; apply GlobalTheory.CompanionTheory.RSCoord.coord_exists <;> assumption)
end _root_.GlobalTheory.T
