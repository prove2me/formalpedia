-- Prove2me | solution 1 for GlobalTheory.Hk.ShortInt.err_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:55.234133+00:00
-- url     : https://prove2.me/submissions/8174a448-ec89-440e-adc0-febbd3a8e30f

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
theorem _root_.solution {B A c c₇ c₉ C L h : ℝ} (hB : 4 ≤ B) (hA : 0 < A) (hc : 0 < c) (hc₇ : 0 < c₇) (hc₉ : 0 < c₉)
    (hC : 0 < C) (h1 : (A + 2) * c ≤ c₇ / 2) (h2 : c ≤ c₇ * c₉ / (24 * C))
    (hL : Real.log B ≤ c * L) (hh : Real.exp (-c * L) ≤ h) :
    3 * B * C * Real.exp (-c₇ * L) ≤ h * (c₉ / B ^ A) / 4 := by
  have hB0 : 0 < B := by linarith
  have hlog : 1 ≤ Real.log B := by
    rw [Real.le_log_iff_exp_le hB0]; linarith [Real.exp_one_lt_d9]
  have hcL : 1 ≤ c * L := hlog.trans hL
  have hL0 : 0 < L := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  have a1 : B ≤ Real.exp (c * L) := by
    rw [← Real.exp_log hB0]; exact Real.exp_le_exp.2 hL
  have a2 : B ^ A ≤ Real.exp (c * L * A) := by
    rw [Real.rpow_def_of_pos hB0]; apply Real.exp_le_exp.2; gcongr
  have a3 : 12 * C ≤ c₉ * Real.exp (c₇ / 2 * L) := by
    have := Real.add_one_le_exp (c₇ / 2 * L)
    rw [le_div_iff₀ (by positivity)] at h2
    have b1 : c * (24 * C) * L ≤ c₇ * c₉ * L := by gcongr
    have b2 : 24 * C * 1 ≤ 24 * C * (c * L) := by gcongr
    nlinarith
  have hBA : 0 < B ^ A := by positivity
  have a4 : Real.exp (c * L) * Real.exp (c * L * A) * Real.exp (c₇ / 2 * L) * Real.exp (-c₇ * L) ≤
      Real.exp (-c * L) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_right h1 hL0.le]
  rw [mul_div_assoc', div_div, le_div_iff₀ (by positivity)]
  calc 3 * B * C * Real.exp (-c₇ * L) * (B ^ A * 4)
      = B * B ^ A * (12 * C) * Real.exp (-c₇ * L) := by ring
    _ ≤ Real.exp (c * L) * Real.exp (c * L * A) * (c₉ * Real.exp (c₇ / 2 * L)) * Real.exp (-c₇ * L) := by
      gcongr
    _ = Real.exp (c * L) * Real.exp (c * L * A) * Real.exp (c₇ / 2 * L) * Real.exp (-c₇ * L) * c₉ := by
      ring
    _ ≤ h * c₉ := by gcongr; exact a4.trans hh
end GlobalTheory.Hk.ShortInt
