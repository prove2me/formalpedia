-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_weighted_kernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:29:35.769163+00:00
-- url     : https://prove2.me/submissions/3a4cd982-c4c8-44d2-885c-58631f09d952

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_4c.hex_93.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_nat_eq_real
public import Theorems.hex_2d.hex_1f.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_scaledBracketBumpReal_product_integrable
public import Theorems.hex_7b.hex_18.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_scaledBracketBump_le_inv
public import Theorems.hex_c4.hex_05.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_continuous_scaledBracketBump
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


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
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 lam : ℝ)
    (hq0 : SpacedSequence (q.1 0)) (hq1 : SpacedSequence (q.1 1))
    (hlam : 0 < lam) :
    Integrable (fun p : ℝ => scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) := by
  let t0 : ℝ := q.1 0 j
  let t1 : ℝ := q.1 1 j
  have ht0 : 0 < t0 := by simpa [t0] using (hq0 j).1
  have ht1 : 0 < t1 := by simpa [t1] using (hq1 j).1
  by_cases hu : q.2 = 0
  · have hbaseReal := scratch_caseTwo_scaledBracketBumpReal_product_integrable
      2 2 t0 t1 (w0 - w1) (w0 + w1) (by norm_num) (by norm_num) ht0 ht1
    have hbase : Integrable (fun p : ℝ =>
        scaledBracketBump 2 t0 (w0 - w1 - p) *
          scaledBracketBump 2 t1 (w0 + w1 - p)) := by
      convert hbaseReal using 1
      funext p
      norm_num [aux_caseTwo.scratch_scaledBracketBump_nat_eq_real]
    have hcont : Continuous (fun p : ℝ =>
        scaledBracketBump 2 lam p *
          (scaledBracketBump 2 t0 (w0 - w1 - p) *
            scaledBracketBump 2 t1 (w0 + w1 - p))) := by
      exact (scratch_caseTwo_continuous_scaledBracketBump 2 lam).mul
        ((scratch_caseTwo_continuous_scaledBracketBump 2 t0).comp
          (continuous_const.sub continuous_id) |>.mul
        ((scratch_caseTwo_continuous_scaledBracketBump 2 t1).comp
          (continuous_const.sub continuous_id)))
    have htarget : Integrable (fun p : ℝ =>
        scaledBracketBump 2 lam p *
          (scaledBracketBump 2 t0 (w0 - w1 - p) *
            scaledBracketBump 2 t1 (w0 + w1 - p))) := by
      refine (hbase.const_mul lam⁻¹).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [] with p
      have hlamB : 0 ≤ scaledBracketBump 2 lam p :=
        aux_scaledBracketBump_nonneg 2 hlam p
      have ht0B : 0 ≤ scaledBracketBump 2 t0 (w0 - w1 - p) :=
        aux_scaledBracketBump_nonneg 2 ht0 _
      have ht1B : 0 ≤ scaledBracketBump 2 t1 (w0 + w1 - p) :=
        aux_scaledBracketBump_nonneg 2 ht1 _
      have hle := scratch_caseTwo_scaledBracketBump_le_inv 2 lam p hlam
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlamB (mul_nonneg ht0B ht1B))]
      calc
        scaledBracketBump 2 lam p *
            (scaledBracketBump 2 t0 (w0 - w1 - p) *
              scaledBracketBump 2 t1 (w0 + w1 - p)) ≤
          lam⁻¹ * (scaledBracketBump 2 t0 (w0 - w1 - p) *
              scaledBracketBump 2 t1 (w0 + w1 - p)) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg ht0B ht1B)
        _ = lam⁻¹ *
            (scaledBracketBump 2 t0 (w0 - w1 - p) *
              scaledBracketBump 2 t1 (w0 + w1 - p)) := rfl
    convert htarget using 1
    funext p
    simp [aux_kernelBracketProduct, hu, t0, t1, W]
  · have hu1 : q.2 = 1 := Fin.eq_one_of_ne_zero q.2 hu
    have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hvarReal : Integrable (fun p : ℝ =>
        scaledBracketBumpReal 2 t0 (Real.sqrt 2 * (w0 - p))) := by
      have hbase := (aux_integrable_scaledBracketBumpReal 2 t0 (by norm_num) ht0).comp_mul_left'
        (ne_of_gt hsqrt)
      convert hbase.comp_sub_left w0 using 1
    have hvar : Integrable (fun p : ℝ =>
        scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p))) := by
      convert hvarReal using 1
      funext p
      norm_num [aux_caseTwo.scratch_scaledBracketBump_nat_eq_real]
    let b1 : ℝ := scaledBracketBump 2 t1 (Real.sqrt 2 * w1)
    have hb1 : 0 ≤ b1 := by
      dsimp [b1]
      exact aux_scaledBracketBump_nonneg 2 ht1 _
    have hcont : Continuous (fun p : ℝ =>
        scaledBracketBump 2 lam p *
          (scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) * b1)) := by
      exact (scratch_caseTwo_continuous_scaledBracketBump 2 lam).mul
        ((scratch_caseTwo_continuous_scaledBracketBump 2 t0).comp
          (continuous_const.mul (continuous_const.sub continuous_id)) |>.mul continuous_const)
    have htarget : Integrable (fun p : ℝ =>
        scaledBracketBump 2 lam p *
          (scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) * b1)) := by
      refine (hvar.const_mul (lam⁻¹ * b1)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [] with p
      have hlamB : 0 ≤ scaledBracketBump 2 lam p :=
        aux_scaledBracketBump_nonneg 2 hlam p
      have ht0B : 0 ≤ scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) :=
        aux_scaledBracketBump_nonneg 2 ht0 _
      have hle := scratch_caseTwo_scaledBracketBump_le_inv 2 lam p hlam
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlamB (mul_nonneg ht0B hb1))]
      calc
        scaledBracketBump 2 lam p * (scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) * b1) ≤
          lam⁻¹ * (scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) * b1) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg ht0B hb1)
        _ = (lam⁻¹ * b1) * scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) := by ring
    have hfirst (p : ℝ) :
        (W q.2 (w0 - w1 - p, w0 + w1 - p)).1 = Real.sqrt 2 * (w0 - p) := by
      rw [hu1]
      simp only [W, Fin.isValue]
      apply (div_eq_iff (ne_of_gt hsqrt)).2
      have hsquare : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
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
    have heq : (fun p : ℝ => scaledBracketBump 2 lam p *
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) =
        (fun p : ℝ => scaledBracketBump 2 lam p *
          (scaledBracketBump 2 t0 (Real.sqrt 2 * (w0 - p)) * b1)) := by
      funext p
      unfold aux_kernelBracketProduct
      rw [hfirst p, hsecond p]
    rw [heq]
    exact htarget
end Auto.aux_caseTwo.ScratchCase2Cohesive
