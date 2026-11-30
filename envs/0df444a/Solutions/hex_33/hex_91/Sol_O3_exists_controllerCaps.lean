-- Prove2me | solution 1 for O3.exists_controllerCaps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:05.429169+00:00
-- url     : https://prove2.me/submissions/a17e9d27-a000-4984-8ec8-e82a268de9ce

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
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
theorem _root_.solution (cfg : ControllerConfig) (L R : ℝ)
    (hM : 0 < cfg.initialScale) (hG : 0 < cfg.gradientSizeAtStart)
    (hR : 0 ≤ R) : Nonempty (ControllerCaps cfg L R) := by
  obtain ⟨sCap, hsCap⟩ :=
    pow_unbounded_of_one_lt (L / cfg.initialScale) (by norm_num : (1 : ℝ) < 2)
  have hscaleCap : L < cfg.scaleAt sCap := by
    rw [ControllerConfig.scaleAt]
    exact (div_lt_iff₀ hM).mp hsCap
  obtain ⟨rCap, hrCap⟩ := pow_unbounded_of_one_lt
    (R * cfg.scaleAt sCap / cfg.gradientSizeAtStart) (by norm_num : (1 : ℝ) < 2)
  refine ⟨{
    scaleCap := sCap
    radiusCap := rCap
    scaleDominates := ?_
    radiusDominates := ?_ }⟩
  · intro s hss
    have hp : (2 : ℝ) ^ sCap ≤ (2 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num) hss
    have hm : cfg.scaleAt sCap ≤ cfg.scaleAt s := by
      simpa [ControllerConfig.scaleAt] using
        (mul_le_mul_of_nonneg_right hp hM.le)
    exact hscaleCap.le.trans hm
  · intro s j hss hjj
    have hpScale : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ sCap :=
      pow_le_pow_right₀ (by norm_num) hss
    have hscale : cfg.scaleAt s ≤ cfg.scaleAt sCap := by
      simpa [ControllerConfig.scaleAt] using
        (mul_le_mul_of_nonneg_right hpScale hM.le)
    have hscalePos : 0 < cfg.scaleAt s := by
      exact mul_pos (pow_pos (by norm_num) _) hM
    have hpowRadius : (2 : ℝ) ^ rCap ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) hjj
    have hleft : R * cfg.scaleAt s ≤ R * cfg.scaleAt sCap :=
      mul_le_mul_of_nonneg_left hscale hR
    have hmiddle : R * cfg.scaleAt sCap < (2 : ℝ) ^ rCap * cfg.gradientSizeAtStart :=
      (div_lt_iff₀ hG).mp hrCap
    have hright : (2 : ℝ) ^ rCap * cfg.gradientSizeAtStart ≤
        (2 : ℝ) ^ j * cfg.gradientSizeAtStart :=
      mul_le_mul_of_nonneg_right hpowRadius hG.le
    rw [ControllerConfig.radiusAt, le_div_iff₀ hscalePos]
    exact hleft.trans (hmiddle.le.trans hright)
end O3
