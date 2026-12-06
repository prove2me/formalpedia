-- Prove2me | solution 2 for GlobalTheory.T.relation_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:52:49.281873+00:00
-- url     : https://prove2.me/submissions/407eaba2-ac7f-4de4-a4ed-83ef62254c2f

import Mathlib
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_df.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetryStatement
import Theorems.hex_77.hex_94.Thm_GlobalTheory_CompanionTheory_RelSym_relSymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LocalGlobalAboveLAlt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : RelSymm := by
  first | exact @GlobalTheory.CompanionTheory.RelSym.relSymm | exact GlobalTheory.CompanionTheory.RelSym.relSymm | (intros; apply GlobalTheory.CompanionTheory.RelSym.relSymm <;> assumption)
end _root_.GlobalTheory.T
