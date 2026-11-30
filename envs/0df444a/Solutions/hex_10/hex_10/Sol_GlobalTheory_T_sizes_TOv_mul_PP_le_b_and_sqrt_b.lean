-- Prove2me | solution 1 for GlobalTheory.T.sizes_TOv_mul_PP_le_b_and_sqrt_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:10:07.341935+00:00
-- url     : https://prove2.me/submissions/6136220f-8a8e-4d54-ac73-de1ee64d7443

import Mathlib
import Definitions.hex_1b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOPPLeB
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOPPLeBStatement
import Theorems.hex_b2.hex_ba.Thm_GlobalTheory_EX_szRow_TO_PP_le_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SzRow (fun C D L => (((TOv L.sc : ℕ) : ℝ) * (C.T.CP * zBase L ^ C.T.eP) * L.sc.x ^ C.T.Cb ≤ L.sc.b) ∧ (((TOv L.sc : ℕ) : ℝ) * (C.T.CP * zBase L ^ C.T.eP) ≤ L.sc.b ^ (1 / 2 : ℝ)) ∧ ((C.T.CP * zBase L ^ C.T.eP) ^ 3 * ((TOv L.sc : ℕ) : ℝ) ^ 2 * L.sc.x ^ C.T.Cb ≤ L.sc.b) ∧ ((C.T.CP * zBase L ^ C.T.eP) ^ 3 * ((TOv L.sc : ℕ) : ℝ) ^ 2 ≤ L.sc.b ^ (1 / 2 : ℝ))) := by
  first | exact @GlobalTheory.EX.szRow_TO_PP_le_b | exact GlobalTheory.EX.szRow_TO_PP_le_b | (intros; apply GlobalTheory.EX.szRow_TO_PP_le_b <;> assumption)
end _root_.GlobalTheory.T
