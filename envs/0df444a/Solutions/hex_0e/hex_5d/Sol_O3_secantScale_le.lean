-- Prove2me | solution 1 for O3.secantScale_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:13.291192+00:00
-- url     : https://prove2.me/submissions/dfabdfb1-2138-43f3-bc3a-69db193c12ec

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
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
theorem _root_.solution {d : ℕ} {p q L : ℝ}
    {grad : Point d → Point d} (hLip : LipschitzGradient p q L grad)
    {x₀ z₀ : Point d} (hx : z₀ ≠ x₀) :
    secantScale p q grad x₀ z₀ ≤ L := by
  have hxsub : z₀ - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hden : 0 < lpNorm p (z₀ - x₀) := lpNorm_pos_of_ne_zero hxsub
  rw [secantScale, div_le_iff₀ hden]
  simpa [mul_comm] using hLip z₀ x₀
end O3
