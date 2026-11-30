-- Prove2me | solution 1 for V7.Stage2Resume.amortizationConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:28:40.669499+00:00
-- url     : https://prove2.me/submissions/505dd1bb-1cea-4706-84f2-5a569b82e257

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
import Theorems.hex_c7.hex_f9.Thm_V7_Stage2_one_sub_two_neg_rpow_pos


set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
namespace V7.Stage2Resume
theorem _root_.solution {a : ℝ} (ha : 0 < a) :
    0 < amortizationConstant a := by
  have hden := V7.Stage2.one_sub_two_neg_rpow_pos ha
  unfold amortizationConstant
  have hq : 0 ≤ 4 / (1 - (2 : ℝ) ^ (-a)) ^ (2 : ℕ) :=
    div_nonneg (by norm_num) (sq_nonneg _)
  linarith
end V7.Stage2Resume
