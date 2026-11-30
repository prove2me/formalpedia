-- Prove2me | solution 1 for Auto.aux_caseOne_m1_orientation_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:31.060249+00:00
-- url     : https://prove2.me/submissions/cf9a828a-5743-433d-90ff-372c7c1010bf

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_6b.hex_fc.Thm_Auto_aux_caseOne_twoBumpIntegral_max
public import Theorems.hex_cf.hex_f9.Thm_Auto_aux_caseOne_M1_zero_rescale
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    scaledBracketBumpReal 2 lam w0 *
        (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) ≤
      C_twoBumpEstimate (3 / 2) (3 / 2) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (3 / 2 : ℝ) ((max t0 t1) / Real.sqrt 2)
            (Real.sqrt 2 * w1) := by
  have hJnonneg : 0 ≤
      ∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p) := by
    apply integral_nonneg
    intro p
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  have hreduce : scaledBracketBumpReal 2 lam w0 ≤
      scaledBracketBumpReal (3 / 2 : ℝ) lam w0 :=
    aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 lam w0 hlam (by norm_num)
  have htwo := aux_caseOne_twoBumpIntegral_max (-w1) w1 t0 t1 ht0 ht1
  have htwo' :
      (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
        scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) ≤
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          scaledBracketBumpReal (3 / 2 : ℝ) (max t0 t1) (2 * w1) := by
    simpa [show -w1 - w1 = -(2 * w1) by ring, aux_scaledBracketBumpReal_neg] using htwo
  have hbase :
      scaledBracketBumpReal 2 lam w0 *
          (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) ≤
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 *
            scaledBracketBumpReal (3 / 2 : ℝ) (max t0 t1) (2 * w1)) := by
    calc
      scaledBracketBumpReal 2 lam w0 *
          (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) ≤
          scaledBracketBumpReal (3 / 2 : ℝ) lam w0 *
            (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
              scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) :=
        mul_le_mul_of_nonneg_right hreduce hJnonneg
      _ ≤ scaledBracketBumpReal (3 / 2 : ℝ) lam w0 *
            (C_twoBumpEstimate (3 / 2) (3 / 2) *
              scaledBracketBumpReal (3 / 2 : ℝ) (max t0 t1) (2 * w1)) :=
        mul_le_mul_of_nonneg_left htwo' (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
      _ = C_twoBumpEstimate (3 / 2) (3 / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 *
            scaledBracketBumpReal (3 / 2 : ℝ) (max t0 t1) (2 * w1)) := by ring
  calc
    scaledBracketBumpReal 2 lam w0 *
        (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) ≤
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) lam w0 *
            scaledBracketBumpReal (3 / 2 : ℝ) (max t0 t1) (2 * w1)) := hbase
    _ = C_twoBumpEstimate (3 / 2) (3 / 2) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w0) *
          scaledBracketBumpReal (3 / 2 : ℝ) ((max t0 t1) / Real.sqrt 2)
            (Real.sqrt 2 * w1) := by
      rw [aux_caseOne_M1_zero_rescale]
      ring
end Auto
