-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.coefficient_assumptions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:27:07.430326+00:00
-- url     : https://prove2.me/submissions/1b36f76b-53b3-4e4b-9ae5-686501a626cc

import Definitions.hex_9a.hex_df.Def_V7_Proofs_Stage3BelowTwoResumeS3E_GuardScaling
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_8b.hex_78.Thm_V7_Stage3BelowTwoS3F_coeffC_support
import Theorems.hex_36.hex_b9.Thm_V7_Stage3BelowTwoS3F_coeffC_row_sum
import Theorems.hex_3c.hex_36.Thm_V7_Stage3BelowTwoS3F_coeffB_row_sum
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
    BelowCoefficientAssumptions n (weight n) (increment n)
      (alpha n) (coeffC n) (coeffB n) := by
  refine ⟨?_, ?_, increment_at, coeffC_zero, coeffB_zero, ?_, ?_, ?_, ?_, ?_⟩
  · rw [weight_of_lt hn]
    norm_num
  · rw [weight_at, weight_of_lt (show n - 1 < n by omega)]
    have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      push_cast
      ring
    rw [hcast]
  · intro k hk
    exact ⟨weight_of_lt hk, increment_of_lt hk, fun i => alpha_row hk⟩
  · intro k hk i
    exact ⟨rfl, rfl⟩
  · exact coeffC_row_sum n hn
  · intro k hk i hi
    exact coeffC_support n k i hi
  · exact coeffB_row_sum n hn
end V7.Stage3BelowTwoS3F
