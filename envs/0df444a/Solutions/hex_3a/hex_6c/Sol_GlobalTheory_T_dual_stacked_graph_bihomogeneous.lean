-- Prove2me | solution 1 for GlobalTheory.T.dual_stacked_graph_bihomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:21:28.589804+00:00
-- url     : https://prove2.me/submissions/3dd0dbc2-5c48-4a45-b119-ef70df971002

import Mathlib
import Definitions.hex_53.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneous
import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_76.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedGraphBihomogeneousStatement
import Theorems.hex_86.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graph_bihomog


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
theorem _root_.solution : GroundTheory.Heights₂.Heights.DualStackedGraphBihomog.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.graph_bihomog | exact GlobalTheory.CompanionTheory.Ar.Giv.graph_bihomog | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.graph_bihomog <;> assumption)
end _root_.GlobalTheory.T
