-- Prove2me | solution 1 for GlobalTheory.T.flag_explicit_constant_le_exp_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:35:24.461656+00:00
-- url     : https://prove2.me/submissions/2f27c104-88b2-402d-9812-59448a5a6810

import Mathlib
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagExplicitConstantLeExpNegHalf
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_15.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagExplicitConstantLeExpNegHalfStatement
import Theorems.hex_32.hex_fe.Thm_GlobalTheory_FlagMeas_constantBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ConstantBound := by
  first | exact @GlobalTheory.FlagMeas.constantBound | exact GlobalTheory.FlagMeas.constantBound | (intros; apply GlobalTheory.FlagMeas.constantBound <;> assumption)
end _root_.GlobalTheory.T
