-- Prove2me | solution 1 for GlobalTheory.T.positive_cone_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:57.538648+00:00
-- url     : https://prove2.me/submissions/39a6c82a-1858-4200-b39f-e7b27dcb2fae

import Mathlib
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopyStatement
import Theorems.hex_43.hex_ec.Thm_GlobalTheory_CompanionTheory_SuperHomot_homot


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
theorem _root_.solution : PositivityTheory.RgBcC.Homot := by
  first | exact @GlobalTheory.CompanionTheory.SuperHomot.homot | exact GlobalTheory.CompanionTheory.SuperHomot.homot | (intros; apply GlobalTheory.CompanionTheory.SuperHomot.homot <;> assumption)
end _root_.GlobalTheory.T
