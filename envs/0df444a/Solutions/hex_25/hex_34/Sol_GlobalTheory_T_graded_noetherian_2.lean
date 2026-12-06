-- Prove2me | solution 2 for GlobalTheory.T.graded_noetherian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:48:05.007377+00:00
-- url     : https://prove2.me/submissions/7dceacf0-f59c-4e5d-b171-80de732b058b

import Mathlib
import Definitions.hex_4d.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedNoetherian
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_95.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedNoetherianStatement
import Theorems.hex_79.hex_05.Thm_GlobalTheory_CompanionTheory_GE_GNoeth_gradedNoeth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GradedNoeth := by
  first | exact @GlobalTheory.CompanionTheory.GE.GNoeth.gradedNoeth | exact GlobalTheory.CompanionTheory.GE.GNoeth.gradedNoeth | (intros; apply GlobalTheory.CompanionTheory.GE.GNoeth.gradedNoeth <;> assumption)
end _root_.GlobalTheory.T
