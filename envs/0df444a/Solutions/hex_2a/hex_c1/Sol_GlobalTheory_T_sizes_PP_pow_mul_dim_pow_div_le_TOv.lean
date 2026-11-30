-- Prove2me | solution 1 for GlobalTheory.T.sizes_PP_pow_mul_dim_pow_div_le_TOv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:10:03.988122+00:00
-- url     : https://prove2.me/submissions/6ae1aeea-89fd-4f94-915d-f8905c11f2ff

import Mathlib
import Definitions.hex_fd.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOLower
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_cb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOLowerStatement
import Theorems.hex_cd.hex_2e.Thm_GlobalTheory_EX_szRow_TO_lower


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
theorem _root_.solution : SzRow (fun C D L => ((C.T.CP * zBase L ^ C.T.eP) ^ 4 * ((D.R.f * D.R.r.choose 2 : ℕ) : ℝ) ^ 3 * D.R.k * D.R.f * L.sc.x ^ C.T.Cp / ((D.R.m : ℝ) * L.de2) ≤ ((TOv L.sc : ℕ) : ℝ)) ∧ (((D.R.f * D.R.r.choose 2 : ℕ) : ℝ) * D.R.k / D.R.m ≤ ((TOv L.sc : ℕ) : ℝ))) := by
  first | exact @GlobalTheory.EX.szRow_TO_lower | exact GlobalTheory.EX.szRow_TO_lower | (intros; apply GlobalTheory.EX.szRow_TO_lower <;> assumption)
end _root_.GlobalTheory.T
