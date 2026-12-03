-- Prove2me | solution 1 for Formalism.L2.Col.Wts.lamTrue_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:32:57.625264+00:00
-- url     : https://prove2.me/submissions/fb96790e-4fdc-4e2d-a1ae-1cf1e67086d4

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_4e.hex_89.Thm_Formalism_L2_Col_cast_t_add_one_div_two
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Wts
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R)
namespace Formalism.L2.Col.Wts
theorem _root_.solution (u : Word) (j : ℕ) (τ : X.Tau) (i : Fin (R.N j)) :
    ((W.lamTrue u j τ).w i : ℚ) = (W.lamN u j τ).w i - (j : ℚ) * (((R.t : ℚ) + 1) / 2) := by
  unfold Wts.lamTrue
  show (((W.lamN u j τ).w i + (-((j : ℤ) * (((R.t + 1) / 2 : ℕ) : ℤ))) : ℤ) : ℚ) = _
  simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  rw [cast_t_add_one_div_two R]
  ring
end Formalism.L2.Col.Wts
