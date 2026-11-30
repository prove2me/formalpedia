-- Prove2me | solution 1 for O3.Stage3Anchor.sign_mul_abs_rpow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:06.926242+00:00
-- url     : https://prove2.me/submissions/6e3e1ff8-062b-4a9e-82d5-274f9c06c35e

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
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



set_option autoImplicit true
open O3
open O3.Stage3Anchor
namespace O3.Stage3Anchor
theorem _root_.solution {q a : ℝ} (hq : 1 < q) :
    (SignType.sign a : ℝ) * |a| ^ (q - 1) = |a| ^ (q - 2) * a := by
  by_cases ha : a = 0
  · subst a
    simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]
  · rcases lt_or_gt_of_ne ha with haNeg | haPos
    · have hs : (SignType.sign a : ℝ) = -1 := by
        rw [sign_neg haNeg]
        rfl
      rw [hs, abs_of_neg haNeg]
      have hpw : (-a) ^ (q - 2) * (-a) = (-a) ^ (q - 1) := by
        calc
          (-a) ^ (q - 2) * (-a) = (-a) ^ (q - 2) * (-a) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = (-a) ^ ((q - 2) + 1) :=
            (Real.rpow_add (neg_pos.mpr haNeg) _ _).symm
          _ = (-a) ^ (q - 1) := by ring_nf
      calc
        (-1 : ℝ) * (-a) ^ (q - 1) = -((-a) ^ (q - 1)) := by ring
        _ = (-a) ^ (q - 2) * a := by rw [← hpw]; ring
    · have hs : (SignType.sign a : ℝ) = 1 := by
        rw [sign_pos haPos]
        rfl
      rw [hs, abs_of_pos haPos, one_mul]
      calc
        a ^ (q - 1) = a ^ ((q - 2) + 1) := by ring_nf
        _ = a ^ (q - 2) * a ^ (1 : ℝ) := Real.rpow_add haPos _ _
        _ = a ^ (q - 2) * a := by rw [Real.rpow_one]
end O3.Stage3Anchor
