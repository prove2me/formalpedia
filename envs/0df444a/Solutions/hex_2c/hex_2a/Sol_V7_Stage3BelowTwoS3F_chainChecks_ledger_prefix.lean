-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.chainChecks_ledger_prefix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:36.702783+00:00
-- url     : https://prove2.me/submissions/6e700fed-86d0-499a-9322-edc6bcd96820

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_c5.hex_77.Thm_V7_Stage3BelowTwoS3F_chainChecks_ledger
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt


attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (cached : CachedPair d)
    (pre suf : List (Observation d)) :
    ConsecutiveGuardLedger cached
      ⟨pre ++ suf, chainChecks cached.observation pre,
        .radius cached.observation⟩ := by
  intro i hi
  have hiPre : i < pre.length := by
    simpa [chainChecks_length] using hi
  obtain ⟨check, hc, hx, hy⟩ := chainChecks_ledger cached pre i hi
  refine ⟨check, hc, ?_, ?_⟩
  · have hne : (cached.observation :: pre).drop i ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp at hlen
      omega
    rw [show cached.observation :: (pre ++ suf) =
      (cached.observation :: pre) ++ suf by simp,
      List.drop_append_of_le_length (show i ≤
        (cached.observation :: pre).length by simp; omega),
      List.head?_append_of_ne_nil _ hne]
    exact hx
  · have hne : (cached.observation :: pre).drop (i + 1) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp at hlen
      omega
    rw [show cached.observation :: (pre ++ suf) =
      (cached.observation :: pre) ++ suf by simp,
      List.drop_append_of_le_length (show i + 1 ≤
        (cached.observation :: pre).length by simp; omega),
      List.head?_append_of_ne_nil _ hne]
    simpa using hy
end V7.Stage3BelowTwoS3F
