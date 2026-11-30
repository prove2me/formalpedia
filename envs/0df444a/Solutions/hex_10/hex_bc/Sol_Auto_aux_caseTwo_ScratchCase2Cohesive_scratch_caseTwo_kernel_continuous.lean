-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_kernel_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:55.724731+00:00
-- url     : https://prove2.me/submissions/952a187b-2fd1-4f84-a721-29ee30862b63

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_05.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_continuous_scaledBracketBump

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 : ℝ) :
    Continuous (fun p : ℝ =>
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) := by
  let t0 : ℝ := q.1 0 j
  let t1 : ℝ := q.1 1 j
  by_cases hu : q.2 = 0
  · have hcont : Continuous (fun p : ℝ =>
        scaledBracketBump 2 t0 (w0 - w1 - p) *
          scaledBracketBump 2 t1 (w0 + w1 - p)) := by
      exact ((scratch_caseTwo_continuous_scaledBracketBump 2 t0).comp
        (continuous_const.sub continuous_id)).mul
        ((scratch_caseTwo_continuous_scaledBracketBump 2 t1).comp
          (continuous_const.sub continuous_id))
    convert hcont using 1
    funext p
    simp [aux_kernelBracketProduct, hu, t0, t1, W]
  · have hu1 : q.2 = 1 := Fin.eq_one_of_ne_zero q.2 hu
    have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hfirst (p : ℝ) :
        (W q.2 (w0 - w1 - p, w0 + w1 - p)).1 = Real.sqrt 2 * (w0 - p) := by
      rw [hu1]
      simp only [W, Fin.isValue]
      apply (div_eq_iff (ne_of_gt hsqrt)).2
      calc
        (w0 - w1 - p) + (w0 + w1 - p) = 2 * (w0 - p) := by ring
        _ = (Real.sqrt 2 * (w0 - p)) * Real.sqrt 2 := by
          calc
            2 * (w0 - p) = (Real.sqrt 2)^2 * (w0 - p) := by
              rw [show (Real.sqrt 2)^2 = 2 by norm_num]
            _ = (Real.sqrt 2 * (w0 - p)) * Real.sqrt 2 := by ring
    have hsecond (p : ℝ) :
        (W q.2 (w0 - w1 - p, w0 + w1 - p)).2 = Real.sqrt 2 * w1 := by
      rw [hu1]
      simp only [W, Fin.isValue]
      apply (div_eq_iff (ne_of_gt hsqrt)).2
      calc
        -(w0 - w1 - p) + (w0 + w1 - p) = 2 * w1 := by ring
        _ = (Real.sqrt 2 * w1) * Real.sqrt 2 := by
          calc
            2 * w1 = (Real.sqrt 2)^2 * w1 := by
              rw [show (Real.sqrt 2)^2 = 2 by norm_num]
            _ = (Real.sqrt 2 * w1) * Real.sqrt 2 := by ring
    have hcont : Continuous (fun p : ℝ =>
        scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) *
          scaledBracketBump 2 t1 (Real.sqrt 2 * w1)) := by
      exact ((scratch_caseTwo_continuous_scaledBracketBump 2 t0).comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul continuous_const
    have heq : (fun p : ℝ =>
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) =
        (fun p : ℝ => scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) *
          scaledBracketBump 2 t1 (Real.sqrt 2 * w1)) := by
      funext p
      unfold aux_kernelBracketProduct
      rw [hfirst p, hsecond p]
    rw [heq]
    exact hcont
end Auto.aux_caseTwo.ScratchCase2Cohesive
