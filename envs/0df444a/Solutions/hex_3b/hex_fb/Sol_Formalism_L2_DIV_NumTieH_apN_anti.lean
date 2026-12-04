-- Prove2me | solution 1 for Formalism.L2.DIV.NumTieH.apN_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:23:11.872154+00:00
-- url     : https://prove2.me/submissions/ac5785a6-c184-41a1-9a18-97e7edba3aa1

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_41.hex_a4.Thm_Formalism_L2_DIV_NumTieH_aPlusQ_anti
import Theorems.hex_4d.hex_e7.Thm_Formalism_L2_DIV_NumTieH_apN_cast
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.R.m) (z : Bool × HH D) {i l : ℕ} (hil : i < l) (hl : l < (D.R.sigW j).1) :
    (ofRecord D L Del h0).apN j z l ≤ (ofRecord D L Del h0).apN j z i := by
  have el := apN_cast D L Del h0 h1 hj z hl
  have ei := apN_cast D L Del h0 h1 hj z (show i < (D.R.sigW j).1 by omega)
  have h := aPlusQ_anti D hj (tauPl D z) hil.le hl
  have : (((ofRecord D L Del h0).apN j z l : ℕ) : ℝ) ≤ (((ofRecord D L Del h0).apN j z i : ℕ) : ℝ) := by
    rw [el, ei]; unfold DV.aPlus; exact_mod_cast h
  exact_mod_cast this
end Formalism.L2.DIV.NumTieH
