-- Prove2me | solution 1 for Formalism.L2.DIV.baseChangePairing_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:16:58.074522+00:00
-- url     : https://prove2.me/submissions/e49687a3-f1e5-4721-930e-9e6e346f8490

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_fe.hex_91.Thm_Formalism_L2_DIV_bc_map_blockAct
import Theorems.hex_89.hex_78.Thm_Formalism_L2_DIV_bc_map_fockS
import Theorems.hex_47.hex_48.Thm_Formalism_L2_DIV_bc_map_extNorm
import Theorems.hex_46.hex_e9.Thm_Formalism_L2_DIV_bc_map_gramTw
import Theorems.hex_78.hex_50.Thm_Formalism_L2_DIV_fockL_apply
import Theorems.hex_e4.hex_a7.Thm_Formalism_L2_DIV_pairP_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution : BaseChangePair := by
  intro K K' _ _ _ _ j hj ι _ n lam G F F'
  rw [pairP_apply, pairP_apply, fockL_apply, fockL_apply, map_mul, map_div₀, bc_map_gramTw, bc_map_extNorm j hj,
    ← bc_map_fockS j hj, bc_map_blockAct]
  rfl
end Formalism.L2.DIV
