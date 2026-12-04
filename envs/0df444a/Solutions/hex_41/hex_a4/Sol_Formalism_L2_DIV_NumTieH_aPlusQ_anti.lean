-- Prove2me | solution 1 for Formalism.L2.DIV.NumTieH.aPlusQ_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:45:57.554269+00:00
-- url     : https://prove2.me/submissions/17c923b4-b1dd-4a30-8409-81a9b6505b23

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_31.hex_88.Thm_Formalism_L2_DIV_NumTieH_aPlusQ_succ_le
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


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
theorem _root_.solution {j : ℕ} (hj : j ≤ D.R.m) (τ : D.what₂.Tau) {i l : ℕ} (hil : i ≤ l) (hl : l < (D.R.sigW j).1) :
    DV.aPlusQ D j τ l ≤ DV.aPlusQ D j τ i := by
  induction l, hil using Nat.le_induction with
  | base => exact le_rfl
  | succ l hil ih => exact (aPlusQ_succ_le D hj τ hl).trans (ih (by omega))
end Formalism.L2.DIV.NumTieH
