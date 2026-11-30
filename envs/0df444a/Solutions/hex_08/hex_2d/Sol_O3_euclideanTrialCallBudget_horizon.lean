-- Prove2me | solution 1 for O3.euclideanTrialCallBudget_horizon
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:57:23.922655+00:00
-- url     : https://prove2.me/submissions/ca0b8fbd-e6c1-4914-b61d-5c994b3a49b1

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Theorems.hex_9e.hex_4b.Thm_O3_euclideanTrialCallBudget_diagonal
import Theorems.hex_10.hex_88.Thm_O3_euclideanHorizon_real_le
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {kappa : ℝ} (hkappa : 1 ≤ kappa) :
    (euclideanTrialCallBudget (euclideanHorizon kappa)
      (euclideanHorizon kappa) : ℝ) ≤ 10 * Real.sqrt kappa := by
  have hkappa0 : 0 ≤ kappa := le_trans (by norm_num) hkappa
  have hh := euclideanHorizon_real_le (kappa := kappa)
  have hsqrt : 1 ≤ Real.sqrt kappa := by
    exact (Real.le_sqrt (by norm_num) hkappa0).2 (by simpa using hkappa)
  rw [euclideanTrialCallBudget_diagonal]
  push_cast
  nlinarith
end O3
