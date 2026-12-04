-- Prove2me | solution 1 for Formalism.L2.DIV.NumTieH.aPlusQ_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:35:38.650305+00:00
-- url     : https://prove2.me/submissions/be2a6991-078e-4d7e-b1ff-f350c248ded1

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
import Theorems.hex_af.hex_0b.Thm_Formalism_L2_DIV_NumTieH_sigPar_succ
import Theorems.hex_ec.hex_6a.Thm_Formalism_BasicNotions_DV_aPlusQ_eq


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
theorem _root_.solution {j : ℕ} (hj : j ≤ D.R.m) (τ : D.what₂.Tau) {i : ℕ} (hi : i + 1 < (D.R.sigW j).1) :
    DV.aPlusQ D j τ (i + 1) ≤ DV.aPlusQ D j τ i := by
  have hp : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
  have h := sigPar_succ D τ i (by omega)
  rw [DV.aPlusQ_eq, DV.aPlusQ_eq]
  push_cast
  linarith
end Formalism.L2.DIV.NumTieH
