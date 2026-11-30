-- Prove2me | solution 1 for O3.belowWeight_four_condition_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:43.164824+00:00
-- url     : https://prove2.me/submissions/6f35e4c5-b3cb-4d6e-9ceb-b5a02a007d1f

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_c3.hex_41.Thm_O3_condition_le_conditionBar
import Theorems.hex_04.hex_5e.Thm_O3_one_le_conditionBar
import Theorems.hex_fb.hex_c5.Thm_O3_conditionBar_nonneg
import Theorems.hex_10.hex_4e.Thm_O3_condition_nonneg
import Theorems.hex_ed.hex_c5.Thm_O3_sqrt_four_condition_le
import Theorems.hex_64.hex_ed.Thm_O3_log_exp_one_add_conditionBar_ge_one
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_aa.hex_24.Thm_O3_aboveAccumulatedWeight_zero
import Theorems.hex_6f.hex_da.Thm_O3_aboveLevel_zero
import Theorems.hex_f4.hex_0d.Thm_O3_abovePhaseTrace_length
import Theorems.hex_7e.hex_5b.Thm_O3_aboveRestartTrace_length
import Theorems.hex_69.hex_64.Thm_O3_belowPhaseTrace_length
import Theorems.hex_5a.hex_0e.Thm_O3_belowWeightIncrement_zero
import Theorems.hex_83.hex_05.Thm_O3_belowWeight_one
import Theorems.hex_06.hex_1c.Thm_O3_belowWeight_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.aboveAccumulatedWeight_zero
attribute [local simp] O3.aboveLevel_zero
attribute [local simp] O3.abovePhaseTrace_length
attribute [local simp] O3.aboveRestartTrace_length
attribute [local simp] O3.belowPhaseTrace_length
attribute [local simp] O3.belowWeightIncrement_zero
attribute [local simp] O3.belowWeight_one
attribute [local simp] O3.belowWeight_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p) :
    belowWrapperWeight (4 * P.condition) ≤
      4 * belowWrapperWeight P.conditionBar := by
  unfold belowWrapperWeight
  have hK := condition_nonneg P
  have hB := conditionBar_nonneg P
  have hsqrt := sqrt_four_condition_le P
  have harg : Real.exp 1 + 4 * P.condition ≤
      Real.exp 1 + 4 * P.conditionBar := by
    linarith [condition_le_conditionBar P]
  have hpoly : Real.exp 1 + 4 * P.conditionBar ≤
      (Real.exp 1 + P.conditionBar) ^ 2 := by
    have he : 2 < Real.exp 1 := by
      convert Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num) using 1 <;>
        norm_num
    nlinarith [one_le_conditionBar P]
  have hleft : 0 < Real.exp 1 + 4 * P.condition := by positivity
  have hright : 0 < (Real.exp 1 + P.conditionBar) ^ 2 := by positivity
  have hlog : Real.log (Real.exp 1 + 4 * P.condition) ≤
      Real.log ((Real.exp 1 + P.conditionBar) ^ 2) :=
    Real.strictMonoOn_log.monotoneOn hleft hright (harg.trans hpoly)
  rw [Real.log_pow] at hlog
  have hlognonneg : 0 ≤ Real.log (Real.exp 1 + 4 * P.condition) := by
    apply Real.log_nonneg
    have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    linarith
  have hbarlog : 0 ≤ Real.log (Real.exp 1 + P.conditionBar) :=
    (zero_le_one.trans (log_exp_one_add_conditionBar_ge_one P))
  have hmul := mul_le_mul hsqrt hlog hlognonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _))
  calc
    Real.sqrt (4 * P.condition) * Real.log (Real.exp 1 + 4 * P.condition)
        ≤ 2 * Real.sqrt P.conditionBar *
            (2 * Real.log (Real.exp 1 + P.conditionBar)) := by simpa using hmul
    _ = 4 * (Real.sqrt P.conditionBar *
          Real.log (Real.exp 1 + P.conditionBar)) := by ring
end O3
