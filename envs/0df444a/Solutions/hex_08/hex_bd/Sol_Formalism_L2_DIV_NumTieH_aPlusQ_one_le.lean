-- Prove2me | solution 1 for Formalism.L2.DIV.NumTieH.aPlusQ_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:04:18.195208+00:00
-- url     : https://prove2.me/submissions/5771cc51-bf35-4be8-b5bb-096818bbcfea

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_41.hex_a4.Thm_Formalism_L2_DIV_NumTieH_aPlusQ_anti
import Theorems.hex_dd.hex_da.Thm_Formalism_BasicNotions_DV_aPlusQ_last
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans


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
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.R.m) (τ : D.what₂.Tau) {i : ℕ} (hi : i < (D.R.sigW j).1) :
    1 ≤ DV.aPlusQ D j τ i := by
  have hp : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
  exact (DV.aPlusQ_last D j h1 hj τ).trans (aPlusQ_anti D hj τ (by omega) (by omega))
end Formalism.L2.DIV.NumTieH
