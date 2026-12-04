-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.finrank_ramFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:29:30.254344+00:00
-- url     : https://prove2.me/submissions/378051d1-e80e-4409-b4d9-0910ca8f46dc

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_cb.hex_77.Thm_Formalism_L2_Col_RamFun_card_ne
import Theorems.hex_44.hex_a7.Thm_Formalism_L2_Col_RamFun_trace_eL
import Theorems.hex_5d.hex_06.Thm_Formalism_L2_Col_RamFun_isProj_eL
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.RamFun
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
variable [FiniteDimensional K M]
namespace Formalism.L2.Col.RamFun
theorem _root_.solution : finrank K (ramFun K G M) = finrank K M * ∏ i, (Fintype.card (G i) - 1) := by
  have h := (isProj_eL (K := K) (G := G) (M := M)).trace
  rw [trace_eL (Finset.nodup_toList _), LinearMap.trace_one, Finset.prod_map_toList] at h
  have hV : finrank K ((∀ i, G i) → M) = (∏ i, Fintype.card (G i)) * finrank K M := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]
  have hc : ∀ i, ((Fintype.card (G i) - 1 : ℕ) : K) =
      (Fintype.card (G i) : K) * (1 - (Fintype.card (G i) : K)⁻¹) := by
    intro i
    rw [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card (G i)), Nat.cast_one, mul_sub, mul_one,
      mul_inv_cancel₀ (card_ne (K := K) (G := G) i)]
  rw [hV] at h
  apply Nat.cast_injective (R := K)
  rw [← h]
  simp only [Nat.cast_mul, Nat.cast_prod]
  rw [Finset.prod_congr rfl fun i _ => hc i, Finset.prod_mul_distrib]
  ring
end Formalism.L2.Col.RamFun
