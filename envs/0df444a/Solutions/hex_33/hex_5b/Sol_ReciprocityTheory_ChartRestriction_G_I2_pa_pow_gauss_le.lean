-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.pa_pow_gauss_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:20:28.109298+00:00
-- url     : https://prove2.me/submissions/ebc08fbe-d676-4ec2-acec-2548a899a41b

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Theorems.hex_89.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_one_add_pow_le
import Theorems.hex_fa.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_I2_pow_mul_exp_neg_mul_sq_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (n : ℕ) {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (1 + t) ^ n * Real.exp (-b * t ^ 2) ≤
      2 ^ n * (2 + n.factorial * (2 / b) ^ n) * Real.exp (-(b / 2) * t ^ 2) := by
  have h1 := pow_mul_exp_neg_mul_sq_le n hb ht
  have h2 : Real.exp (-b * t ^ 2) ≤ Real.exp (-(b / 2) * t ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  have h3 := pa_one_add_pow_le n ht
  have hE : 0 ≤ Real.exp (-b * t ^ 2) := (Real.exp_pos _).le
  calc (1 + t) ^ n * Real.exp (-b * t ^ 2) ≤ 2 ^ n * (1 + t ^ n) * Real.exp (-b * t ^ 2) :=
        mul_le_mul_of_nonneg_right h3 hE
    _ = 2 ^ n * (Real.exp (-b * t ^ 2) + t ^ n * Real.exp (-b * t ^ 2)) := by ring
    _ ≤ 2 ^ n * (Real.exp (-(b / 2) * t ^ 2) + (1 + n.factorial * (2 / b) ^ n) *
        Real.exp (-(b / 2) * t ^ 2)) := by gcongr
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.G.I2
