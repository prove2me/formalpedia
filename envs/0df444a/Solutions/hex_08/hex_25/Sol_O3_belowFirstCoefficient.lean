-- Prove2me | solution 1 for O3.belowFirstCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:49:38.598802+00:00
-- url     : https://prove2.me/submissions/0a988333-987c-4769-9e92-39a9005caa04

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
theorem _root_.solution {M tau : ℝ} (hM : M ≠ 0) :
    M * (belowWeightIncrement M tau 0) ^ 2 / belowWeight M tau 1 = 1 := by
  simp only [belowWeightIncrement_zero, belowWeight_one]
  field_simp [hM]
end O3
