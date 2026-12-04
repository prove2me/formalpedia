-- Prove2me | solution 1 for Formalism.L2.DIV.NumTieH.Lp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:25:54.753638+00:00
-- url     : https://prove2.me/submissions/d180c60a-a305-49a8-afe7-cd4c5a167e5d

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_0c.hex_17.Thm_Formalism_L2_DIV_ofRecord_rd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
namespace Formalism.L2.DIV.NumTieH
theorem _root_.solution : (ofRecord D L Del h0).Lp = DV.Lprime D L := by
  unfold NumDatum.Lp DV.Lprime
  rw [ofRecord_rd]
end Formalism.L2.DIV.NumTieH
