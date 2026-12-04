-- Prove2me | solution 1 for PiNormality.ClearedMinor.cheap_count_of_collision
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:52.949856+00:00
-- url     : https://prove2.me/submissions/08917899-f244-4939-9e78-e98ec8998c27

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
open OAI.PiExponent

namespace PiNormality.ClearedMinor

/-- The collision estimate already used on the analytic side forces the cheap-tag
count needed by the strengthened arithmetic side. -/
theorem _root_.PiBaseBProof.PiNormality_ClearedMinor_cheap_count_of_collision {K M N : ℕ} {w H c η : ℝ}
    (hw : 0 < w) (hH : w ≤ H) (hK : 2 * K ≤ w)
    (hc1 : c ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hrate : 1 ≤ c * η ^ 2 * (M : ℝ) / (H * N)) :
    ((K * (⌊H / w⌋₊ + 1) * N : ℕ) : ℝ) ≤ η * M := by
  have hp : 0 < H := hw.trans_le hH
  have hN : N ≠ 0 := by
    intro hz
    simp [hz] at hrate
    linarith
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hfloor : (⌊H / w⌋₊ : ℝ) ≤ H / w := Nat.floor_le (div_nonneg hp.le hw.le)
  have h1 : 1 ≤ H / w := (le_div_iff₀ hw).mpr (by linarith)
  have h2 : (⌊H / w⌋₊ : ℝ) + 1 ≤ 2 * (H / w) := by linarith
  have h3 : (K : ℝ) * ((⌊H / w⌋₊ : ℝ) + 1) ≤ H := calc
    _ ≤ K * (2 * (H / w)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((2 * K : ℝ) / w) * H := by ring
    _ ≤ 1 * H := mul_le_mul_of_nonneg_right ((div_le_one hw).mpr hK) hp.le
    _ = H := one_mul _
  have hsum := (le_div_iff₀ (mul_pos hp hn)).mp hrate
  have hsquare : η ^ 2 ≤ η := by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη1)]
  have hcη : c * η ^ 2 ≤ η := (mul_le_of_le_one_left (sq_nonneg _) hc1).trans hsquare
  push_cast
  exact (mul_le_mul_of_nonneg_right h3 hn.le).trans
    ((by linarith : H * (N : ℝ) ≤ c * η ^ 2 * (M : ℝ)).trans
      (mul_le_mul_of_nonneg_right hcη (Nat.cast_nonneg _)))

end PiNormality.ClearedMinor

theorem solution : type_of% @PiBaseBProof.PiNormality_ClearedMinor_cheap_count_of_collision := @PiBaseBProof.PiNormality_ClearedMinor_cheap_count_of_collision
