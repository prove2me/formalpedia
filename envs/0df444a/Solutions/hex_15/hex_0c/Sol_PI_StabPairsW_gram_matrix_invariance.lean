-- Prove2me | solution 1 for PI.StabPairsW.gram_matrix_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:14.649758+00:00
-- url     : https://prove2.me/submissions/6b2a4202-62a2-4716-80d7-8e66657d49fa

import Definitions.hex_83.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_StabPairsOf
import Definitions.hex_75.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_Forward
import Definitions.hex_6a.hex_7b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FrameInd
import Definitions.hex_4d.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_Assembly
import Theorems.hex_9e.hex_d0.Thm_PI_StabPairsW_gramInv_of
import Theorems.hex_f9.hex_a1.Thm_frameInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.StabPairsW
namespace PI.StabPairsW
theorem _root_.solution : GramInv := gramInv_of frameInd
end PI.StabPairsW
