-- Prove2me | solution 1 for V7.Stage4AboveTwo.gamma_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:23:14.145221+00:00
-- url     : https://prove2.me/submissions/4462a715-556d-4e61-99dc-800d02d8ef95

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants
import Theorems.hex_9c.hex_83.Thm_V7_Stage4AboveTwo_budgetConstant_pos

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p eta : ℝ} {n : ℕ} (hp : 2 < p)
    (heta : 0 < eta) (hn : 1 ≤ n) : 0 < aboveGamma p eta n := by
  unfold aboveGamma
  apply Real.rpow_pos_of_pos
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  exact div_pos heta
    (mul_pos (mul_pos (by norm_num) (budgetConstant_pos hp)) hnpos)
end V7.Stage4AboveTwo
