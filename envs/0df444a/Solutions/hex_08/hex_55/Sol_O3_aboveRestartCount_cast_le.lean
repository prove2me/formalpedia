-- Prove2me | solution 1 for O3.aboveRestartCount_cast_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:08:01.673299+00:00
-- url     : https://prove2.me/submissions/2c40c138-14ff-4f9c-b15a-0df9ef2b2e18

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_58.hex_61.Def_O3_AboveTwo
import Theorems.hex_aa.hex_24.Thm_O3_aboveAccumulatedWeight_zero
import Theorems.hex_6f.hex_da.Thm_O3_aboveLevel_zero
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


attribute [local simp] O3.aboveAccumulatedWeight_zero
attribute [local simp] O3.aboveLevel_zero

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution {Delta0 delta : ℝ}
    (hdelta : 0 < delta) (horder : delta ≤ Delta0) :
    (aboveRestartCount Delta0 delta : ℝ) ≤
      Real.logb 2 (Delta0 / delta) + 1 := by
  have hratio : 1 ≤ Delta0 / delta := (le_div_iff₀ hdelta).2 (by simpa)
  have hlog : 0 ≤ Real.logb 2 (Delta0 / delta) :=
    Real.logb_nonneg (by norm_num) hratio
  exact (Nat.ceil_lt_add_one hlog).le
end O3
