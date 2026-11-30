-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.clippedCoordinate_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:12.754108+00:00
-- url     : https://prove2.me/submissions/cb1bb407-cfab-4f62-9f92-10cefca7c991

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (H x y : ℝ) :
    |clippedCoordinate H x - clippedCoordinate H y| ≤
      |x / H - 2 - (y / H - 2)| := by
  have hmin := norm_inf_sub_inf_le_norm
    (max (-1) (x / H - 2)) (max (-1) (y / H - 2)) (1 : ℝ)
  have hmax := norm_sup_sub_sup_le_norm
    (x / H - 2) (y / H - 2) (-1 : ℝ)
  have hmin' : |clippedCoordinate H x - clippedCoordinate H y| ≤
      |max (-1) (x / H - 2) - max (-1) (y / H - 2)| := by
    simpa [clippedCoordinate, Real.norm_eq_abs, min_comm] using hmin
  have hmax' : |max (-1) (x / H - 2) - max (-1) (y / H - 2)| ≤
      |x / H - 2 - (y / H - 2)| := by
    simpa [Real.norm_eq_abs, max_comm] using hmax
  exact hmin'.trans hmax'
end V7.Stage6StrictDeterministic
