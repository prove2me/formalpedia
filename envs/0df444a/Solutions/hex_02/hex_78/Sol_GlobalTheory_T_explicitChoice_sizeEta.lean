-- Prove2me | solution 1 for GlobalTheory.T.explicitChoice_sizeEta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:30.93491+00:00
-- url     : https://prove2.me/submissions/35d14bd1-da89-49b2-be15-80b8a1f43134

import Mathlib
import Definitions.hex_fc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeEta
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_ca.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeEtaStatement
import Theorems.hex_ac.hex_f5.Thm_GlobalTheory_EX_szRow_sizeEta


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
theorem _root_.solution : SzRow (fun _ _ L => SizeEta L) := by
  first | exact @GlobalTheory.EX.szRow_sizeEta | exact GlobalTheory.EX.szRow_sizeEta | (intros; apply GlobalTheory.EX.szRow_sizeEta <;> assumption)
end _root_.GlobalTheory.T
