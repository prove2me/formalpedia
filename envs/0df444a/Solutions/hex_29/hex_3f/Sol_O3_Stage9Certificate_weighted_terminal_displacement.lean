-- Prove2me | solution 1 for O3.Stage9Certificate.weighted_terminal_displacement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:22.21255+00:00
-- url     : https://prove2.me/submissions/7566898b-52f1-4331-84c5-f13e673ee766

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero



set_option autoImplicit true
open O3
open O3.Stage9Certificate
namespace O3.Stage9Certificate
theorem _root_.solution (n : ℕ) (w v : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, w i * (v n - v i)) =
      ∑ k ∈ Finset.range n,
        (∑ i ∈ Finset.range (k + 1), w i) * (v (k + 1) - v k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsplit :
          (∑ i ∈ Finset.range n, w i * (v (n + 1) - v i)) =
            (∑ i ∈ Finset.range n, w i * (v n - v i)) +
              (∑ i ∈ Finset.range n, w i) * (v (n + 1) - v n) := by
        calc
          _ = ∑ i ∈ Finset.range n,
              (w i * (v n - v i) + w i * (v (n + 1) - v n)) := by
                apply Finset.sum_congr rfl
                intro i _
                ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hsplit, ih, Finset.sum_range_succ]
      ring
end O3.Stage9Certificate
