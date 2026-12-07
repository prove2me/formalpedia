-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.sign_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:25:41.125644+00:00
-- url     : https://prove2.me/submissions/a65593e9-8fb2-4c81-95d5-c1ad9b51001b

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_15.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ramE_eq
import Theorems.hex_fd.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sgZ_apply
import Theorems.hex_84.hex_11.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_ramIdx_pos__3b21bd58e338
import Theorems.hex_00.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sgw_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hm : D.R.m = m) (u : D.what₂.Word) (z : slopeLatticeData.FinPl D.what₂.LL) :
    ((sgZ L u z : ℤ) : ℝ) / LChain2.ramE z ≤ (famOf L m A).sgw u z := by
  rw [sgw_eq L m A hm, sgZ_apply, ramE_eq, div_le_iff₀ (ramIdx_pos' _)]
  have := Int.floor_le (DV.ur D (plB D z) (L.sg u (plB D z)))
  unfold DV.ur at this ⊢
  linarith
end Formalism.L2.GlobalTheoryTheory.FamRec
