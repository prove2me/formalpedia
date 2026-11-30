-- Prove2me | solution 1 for GlobalTheory.Hk.ShortInt.exc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:58.401205+00:00
-- url     : https://prove2.me/submissions/53f5a239-2115-45b4-b56e-36441130f261

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionZeroFreeRegionStatement
import Definitions.hex_34.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionUniqueSimpleExceptionalZeroStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZeroStatement
import Definitions.hex_b4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRayClassLFunctionRealZeroFarFromOneStatement
import Definitions.hex_ee.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrivialClassShortInterval
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.ShortInt
namespace GlobalTheory.Hk.ShortInt
theorem _root_.solution {X h β δ : ℝ} (hX : Real.exp 1 ≤ X) (hh : 0 ≤ h) (hβ : 3 / 4 ≤ β) (hδ : 0 < δ)
    (hδβ : δ ≤ 1 - β) : (X * (1 + h)) ^ β / β - X ^ β / β ≤ h * X * (1 - δ / 2) := by
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hβ0 : 0 < β := by linarith
  have h1 : (1 + h) ^ β ≤ 1 + β * h := rpow_one_add_le_one_add_mul_self (by linarith) hβ0.le (by linarith)
  have hlog : 1 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hX0]; exact hX
  have h2 : X ^ β ≤ X * (1 - δ / 2) := by
    have e1 : X ^ β = X * Real.exp (-(Real.log X * (1 - β))) := by
      rw [Real.rpow_def_of_pos hX0]
      conv_rhs => rw [← Real.exp_log hX0]
      rw [Real.log_exp, ← Real.exp_add]
      congr 1; ring
    rw [e1]
    gcongr
    have e2 : Real.exp (-(Real.log X * (1 - β))) ≤ Real.exp (-δ) := by
      apply Real.exp_le_exp.2
      nlinarith
    refine e2.trans ?_
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have := Real.add_one_le_exp δ
    have h3 : 0 ≤ 1 - δ / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this h3]
  rw [Real.mul_rpow hX0.le (by linarith), ← sub_div, div_le_iff₀ hβ0]
  have hp : 0 ≤ X ^ β := by positivity
  calc X ^ β * (1 + h) ^ β - X ^ β ≤ X ^ β * (1 + β * h) - X ^ β := by gcongr
    _ = X ^ β * (β * h) := by ring
    _ ≤ X * (1 - δ / 2) * (β * h) := by gcongr
    _ = _ := by ring
end GlobalTheory.Hk.ShortInt
