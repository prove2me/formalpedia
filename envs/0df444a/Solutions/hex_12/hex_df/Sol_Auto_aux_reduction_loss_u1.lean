-- Prove2me | solution 1 for Auto.aux_reduction_loss_u1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:43:37.129324+00:00
-- url     : https://prove2.me/submissions/8e779780-6379-4e9e-9dd6-19f1ad10ca30

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_f4.hex_41.Thm_Auto_aux_reduction_min_scale_third_le
public import Theorems.hex_d0.hex_e4.Thm_Auto_aux_reduction_third_loss_bump_sqrt
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {t0 t1 lam : ℝ} {h : ℕ}
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hscale0 : t0 / lam ≤ Real.rpow 2 (-(h : ℝ)))
    (p w1 : ℝ) :
    min 1 (lam⁻¹ * |p|) *
        scaledBracketBumpReal (3 / 2 : ℝ) t0 (Real.sqrt 2 * p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (Real.sqrt 2 * w1) ≤
      2 * Real.rpow 2 (-((h : ℝ) / 3)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) := by
  let r : ℝ := Real.rpow 2 (-((h : ℝ) / 3))
  have hmin := aux_reduction_min_scale_third_le ht0 hlam hscale0 p
  have hB0 : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) t0 (Real.sqrt 2 * p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht0
  have hB1 : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) t1 (Real.sqrt 2 * w1) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht1
  have hprod : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) t0 (Real.sqrt 2 * p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (Real.sqrt 2 * w1) := mul_nonneg hB0 hB1
  have hfirst := mul_le_mul_of_nonneg_right hmin hprod
  have hlossRaw := aux_reduction_third_loss_bump_sqrt t0 (-p) ht0
  have hloss : Real.rpow (1 + t0⁻¹ * |p|) (1 / 3 : ℝ) *
      scaledBracketBumpReal (3 / 2 : ℝ) t0 (Real.sqrt 2 * p) ≤
        scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) := by
    simpa [abs_neg, aux_scaledBracketBumpReal_neg] using hlossRaw
  have hred1 : scaledBracketBumpReal (3 / 2 : ℝ) t1 (Real.sqrt 2 * w1) ≤
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) :=
    aux_scaledBracketBumpReal_exponent_reduce (7 / 6 : ℝ) (3 / 2 : ℝ) t1
      (Real.sqrt 2 * w1) ht1 (by norm_num)
  have hr : 0 ≤ r := by
    dsimp [r]
    positivity
  have htarget : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) :=
    mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  calc
    min 1 (lam⁻¹ * |p|) * scaledBracketBumpReal (3 / 2 : ℝ) t0 (Real.sqrt 2 * p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t1 (Real.sqrt 2 * w1) ≤
      (r * Real.rpow (1 + t0⁻¹ * |p|) (1 / 3 : ℝ)) *
        (scaledBracketBumpReal (3 / 2 : ℝ) t0 (Real.sqrt 2 * p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (Real.sqrt 2 * w1)) := by
      simpa only [mul_assoc] using hfirst
    _ = r *
        (Real.rpow (1 + t0⁻¹ * |p|) (1 / 3 : ℝ) *
          scaledBracketBumpReal (3 / 2 : ℝ) t0 (Real.sqrt 2 * p)) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (Real.sqrt 2 * w1) := by ring
    _ ≤ r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) := by
      calc
        r *
            (Real.rpow (1 + t0⁻¹ * |p|) (1 / 3 : ℝ) *
              scaledBracketBumpReal (3 / 2 : ℝ) t0 (Real.sqrt 2 * p)) *
              scaledBracketBumpReal (3 / 2 : ℝ) t1 (Real.sqrt 2 * w1) ≤
            r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
              scaledBracketBumpReal (3 / 2 : ℝ) t1 (Real.sqrt 2 * w1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hloss hr) hB1
        _ ≤ r * scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) :=
          mul_le_mul_of_nonneg_left hred1
            (mul_nonneg hr (aux_scaledBracketBumpReal_nonneg _ _ _ ht0))
    _ ≤ 2 * Real.rpow 2 (-((h : ℝ) / 3)) *
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) := by
      dsimp [r] at *
      nlinarith [htarget]
end Auto
