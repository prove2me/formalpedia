-- Prove2me | solution 1 for GlobalTheory.T.sizes_sizeCond_sizeQD_sizePde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:15:50.567287+00:00
-- url     : https://prove2.me/submissions/2fce38a2-88bb-46eb-8299-e6a33f88c3ac

import Mathlib
import Definitions.hex_bb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCondQdPde
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCondQdPdeStatement
import Theorems.hex_fb.hex_42.Thm_GlobalTheory_EX_szRow_cond_qd_pde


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
theorem _root_.solution : SzRow (fun _ _ L => SizeCond L ∧ SizeQD L ∧ SizePde L) := by
  first | exact @GlobalTheory.EX.szRow_cond_qd_pde | exact GlobalTheory.EX.szRow_cond_qd_pde | (intros; apply GlobalTheory.EX.szRow_cond_qd_pde <;> assumption)
end _root_.GlobalTheory.T
