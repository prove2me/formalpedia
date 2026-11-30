-- Prove2me | solution 1 for GlobalTheory.T.sizes_sizeDel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:46:19.337939+00:00
-- url     : https://prove2.me/submissions/9aaa62a1-736b-40bc-a872-e5a24947f6b8

import Mathlib
import Definitions.hex_df.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeDel
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeDelStatement
import Theorems.hex_82.hex_53.Thm_GlobalTheory_EX_szRow_sizeDel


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
theorem _root_.solution : SzRow (fun _ _ L => SizeDel L) := by
  first | exact @GlobalTheory.EX.szRow_sizeDel | exact GlobalTheory.EX.szRow_sizeDel | (intros; apply GlobalTheory.EX.szRow_sizeDel <;> assumption)
end _root_.GlobalTheory.T
