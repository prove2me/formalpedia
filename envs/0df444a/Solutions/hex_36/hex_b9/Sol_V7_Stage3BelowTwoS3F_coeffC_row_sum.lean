-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.coeffC_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:04:03.752524+00:00
-- url     : https://prove2.me/submissions/f04f89ef-75e0-4a83-a6b8-b17cb2888099

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_8d.hex_db.Thm_V7_Stage3BelowTwoS3F_weight_pos
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_eb.hex_9e.Thm_V7_Stage3BelowTwoS3F_weight_succ_relation
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_8b.hex_78.Thm_V7_Stage3BelowTwoS3F_coeffC_support
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) :
    ∀ k ≤ n, (∑ i ∈ Finset.range (k + 1), coeffC n k i) = 1 := by
  intro k hk
  induction k with
  | zero => simp [coeffC]
  | succ k ih =>
      have hkn : k < n := by omega
      have hupos : 0 < weight n (k + 1) := weight_pos hn (by omega)
      have hune : weight n (k + 1) ≠ 0 := hupos.ne'
      rw [Finset.sum_range_succ]
      simp_rw [coeffC]
      have hsupport : coeffC n k (k + 1) = 0 := coeffC_support n k (k + 1) (by omega)
      have hsumc : (∑ x ∈ Finset.range (k + 1), coeffC n k x) = 1 := ih (by omega)
      have hfirst :
          (∑ x ∈ Finset.range (k + 1),
            ((weight n k / weight n (k + 1)) * coeffC n k x +
              ((increment n (k + 1) + increment n k) / weight n (k + 1)) *
                (if x = k + 1 then 1 else 0) -
              (increment n k / weight n (k + 1)) * (if x = k then 1 else 0))) =
          weight n k / weight n (k + 1) -
            increment n k / weight n (k + 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hmul :
            (∑ x ∈ Finset.range (k + 1),
              weight n k / weight n (k + 1) * coeffC n k x) =
              weight n k / weight n (k + 1) := by
          rw [← Finset.mul_sum, hsumc, mul_one]
        rw [hmul]
        simp
      rw [hfirst]
      simp [hsupport]
      field_simp [hune]
      have hrel := weight_succ_relation hn hkn
      linarith
end V7.Stage3BelowTwoS3F
