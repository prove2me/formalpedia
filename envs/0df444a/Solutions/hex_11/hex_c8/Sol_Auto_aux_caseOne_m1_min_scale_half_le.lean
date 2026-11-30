-- Prove2me | solution 1 for Auto.aux_caseOne_m1_min_scale_half_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:21.70912+00:00
-- url     : https://prove2.me/submissions/56601318-71d2-480e-9f22-398e912309b9

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {t lam : ℝ} {h : ℕ}
    (ht : 0 < t) (hlam : 0 < lam)
    (hscale : t / lam ≤ Real.rpow 2 (-(h : ℝ))) (p : ℝ) :
    min 1 (lam⁻¹ * |p|) ≤ Real.rpow 2 (-((h : ℝ) / 2)) *
      Real.sqrt (1 + t⁻¹ * |p|) := by
  let a : ℝ := lam⁻¹ * |p|
  let b : ℝ := t⁻¹ * |p|
  let c : ℝ := Real.rpow 2 (-(h : ℝ))
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity
  have hc : 0 ≤ c := by
    dsimp [c]
    exact Real.rpow_nonneg (by norm_num) _
  have hab : a ≤ c * b := by
    have hid : a = (t / lam) * b := by
      dsimp [a, b]
      field_simp [ne_of_gt ht, ne_of_gt hlam]
    rw [hid]
    exact mul_le_mul_of_nonneg_right hscale hb
  have hmin : min 1 a ≤ Real.sqrt a := by
    by_cases haone : a ≤ 1
    · rw [min_eq_right haone]
      exact (Real.le_sqrt_self_iff).2 haone
    · rw [min_eq_left (le_of_not_ge haone)]
      exact (Real.one_le_sqrt).2 (le_of_not_ge haone)
  have hsqrt : Real.sqrt a ≤ Real.sqrt c * Real.sqrt (1 + b) := by
    calc
      Real.sqrt a ≤ Real.sqrt (c * b) := Real.sqrt_le_sqrt hab
      _ = Real.sqrt c * Real.sqrt b := Real.sqrt_mul hc _
      _ ≤ Real.sqrt c * Real.sqrt (1 + b) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  have hroot : Real.sqrt c = Real.rpow 2 (-((h : ℝ) / 2)) := by
    dsimp [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  simpa [a, b, hroot] using hmin.trans hsqrt
end Auto
