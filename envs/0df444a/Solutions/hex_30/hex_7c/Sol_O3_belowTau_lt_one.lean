-- Prove2me | solution 1 for O3.belowTau_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:31.67437+00:00
-- url     : https://prove2.me/submissions/08ba5ffa-061e-4e76-b68c-8d63923e37bf

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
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
theorem _root_.solution {M lambda sigma : ℝ}
    (hM : 0 < M) (hlambda : 0 < lambda) (hsigma : 0 < sigma) :
    belowTau M lambda sigma < 1 := by
  have hls : 0 < lambda * sigma := mul_pos hlambda hsigma
  have hfrac : 0 < 4 * M / (lambda * sigma) :=
    div_pos (mul_pos (by norm_num) hM) hls
  have hone : 1 < Real.sqrt (1 + 4 * M / (lambda * sigma)) := by
    have hsqrt := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
      (show (1 : ℝ) < 1 + 4 * M / (lambda * sigma) by linarith)
    simpa using hsqrt
  have hden : 0 < 1 + Real.sqrt (1 + 4 * M / (lambda * sigma)) := by
    linarith
  rw [belowTau, div_lt_one hden]
  linarith
end O3
