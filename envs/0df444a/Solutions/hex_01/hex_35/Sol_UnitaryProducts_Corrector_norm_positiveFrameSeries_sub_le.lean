-- Prove2me | solution 1 for UnitaryProducts.Corrector.norm_positiveFrameSeries_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:25.867504+00:00
-- url     : https://prove2.me/submissions/42dd6f44-d26b-4d3c-a443-43bc204fe1ff

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_47.hex_bd.Thm_UnitaryProducts_Corrector_summable_frameLip_majorant
public import Theorems.hex_a2.hex_d8.Thm_UnitaryProducts_Corrector_summable_norm_positiveFrameSeries
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg
public import Theorems.hex_26.hex_fb.Thm_UnitaryProducts_Corrector_norm_pow_sub_pow_le


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (hr : r < 2 * π) :
    ‖positiveFrameSeries a - positiveFrameSeries b‖ ≤ frameLip r * ‖a - b‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg a).trans ha
  have hsa := (summable_norm_positiveFrameSeries a (ha.trans_lt hr)).of_norm
  have hsb := (summable_norm_positiveFrameSeries b (hb.trans_lt hr)).of_norm
  have hdiff : positiveFrameSeries a - positiveFrameSeries b =
      ∑' n : ℕ, (frameCoeff n : ℂ) • (a ^ n - b ^ n) := by
    rw [positiveFrameSeries, positiveFrameSeries, ← hsa.tsum_sub hsb]
    exact tsum_congr fun n ↦ (smul_sub _ _ _).symm
  have hmaj (n : ℕ) : ‖(frameCoeff n : ℂ) • (a ^ n - b ^ n)‖ ≤
      (frameCoeff n * n * r ^ (n - 1)) * ‖a - b‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frameCoeff_nonneg n)]
    exact (mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le ha hb n)
      (frameCoeff_nonneg n)).trans_eq (by ring)
  rw [hdiff, frameLip, ← tsum_mul_right]
  exact tsum_of_norm_bounded ((summable_frameLip_majorant hr0 hr).mul_right _).hasSum hmaj
end UnitaryProducts.Corrector
