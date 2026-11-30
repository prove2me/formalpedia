-- Prove2me | solution 1 for O3.belowBarycenter_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:50.229383+00:00
-- url     : https://prove2.me/submissions/76e48f34-0530-437d-8c9a-8fbfec300b09

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Theorems.hex_5a.hex_0e.Thm_O3_belowWeightIncrement_zero
import Theorems.hex_69.hex_64.Thm_O3_belowPhaseTrace_length
import Theorems.hex_83.hex_05.Thm_O3_belowWeight_one
import Theorems.hex_06.hex_1c.Thm_O3_belowWeight_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.belowPhaseTrace_length
attribute [local simp] O3.belowWeight_one
attribute [local simp] O3.belowWeight_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.belowWeightIncrement_zero

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ} {A a : ℝ}
    (hAa : A + a ≠ 0) (x v vnext : Point d) :
    belowBarycenter A a x vnext - belowBarycenter A a x v =
      (a / (A + a)) • (vnext - v) := by
  funext i
  simp only [belowBarycenter, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, div_eq_mul_inv]
  field_simp [hAa]
  ring
end O3
