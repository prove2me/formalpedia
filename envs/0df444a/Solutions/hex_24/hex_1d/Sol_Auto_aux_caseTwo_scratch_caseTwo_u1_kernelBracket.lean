-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_u1_kernelBracket
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:27.1405+00:00
-- url     : https://prove2.me/submissions/ddbfcae5-5a29-4e75-be57-33b2e84f90b2

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_bc.hex_7c.Thm_Auto_aux_caseTwo_scratch_caseTwo_u1_occurrence

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 lam : ℝ)
    (hqu : q.2 = 1) (ht0 : 0 < q.1 0 j) (ht1 : 0 < q.1 1 j)
    (hlam : 0 < lam) (hscale : Real.sqrt 2 * lam ≤ q.1 0 j) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) ≤
      4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (q.1 0 j)
          (W q.2 (w0 - w1, w0 + w1)).1 *
        scaledBracketBump 2 (q.1 1 j)
          (W q.2 (w0 - w1, w0 + w1)).2 := by
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hWfirst (p : ℝ) :
      (W q.2 (w0 - w1 - p, w0 + w1 - p)).1 =
        Real.sqrt 2 * (w0 - p) := by
    rw [hqu]
    simp only [W, Fin.isValue]
    apply (div_eq_iff (ne_of_gt hsqrt)).2
    have hsquare : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
    calc
      (w0 - w1 - p) + (w0 + w1 - p) = 2 * (w0 - p) := by ring
      _ = (Real.sqrt 2 * (w0 - p)) * Real.sqrt 2 := by
        symm
        calc
          (Real.sqrt 2 * (w0 - p)) * Real.sqrt 2 =
              (Real.sqrt 2) ^ 2 * (w0 - p) := by ring
          _ = 2 * (w0 - p) := by rw [hsquare]
  have hWsecond (p : ℝ) :
      (W q.2 (w0 - w1 - p, w0 + w1 - p)).2 = Real.sqrt 2 * w1 := by
    rw [hqu]
    simp only [W, Fin.isValue]
    apply (div_eq_iff (ne_of_gt hsqrt)).2
    have hsquare : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
    calc
      -(w0 - w1 - p) + (w0 + w1 - p) = 2 * w1 := by ring
      _ = (Real.sqrt 2 * w1) * Real.sqrt 2 := by
        symm
        calc
          (Real.sqrt 2 * w1) * Real.sqrt 2 = (Real.sqrt 2) ^ 2 * w1 := by ring
          _ = 2 * w1 := by rw [hsquare]
  have hWbase0 : (W q.2 (w0 - w1, w0 + w1)).1 = Real.sqrt 2 * w0 := by
    simpa using hWfirst 0
  have hWbase1 : (W q.2 (w0 - w1, w0 + w1)).2 = Real.sqrt 2 * w1 := by
    simpa using hWsecond 0
  calc
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) =
        ∫ p : ℝ, scaledBracketBump 2 lam p *
          scaledBracketBump 2 (q.1 0 j) (Real.sqrt 2 * (w0 - p)) *
          scaledBracketBump 2 (q.1 1 j) (Real.sqrt 2 * w1) := by
      apply integral_congr_ae
      filter_upwards [] with p
      simp [aux_kernelBracketProduct, hWfirst p, hWsecond p]
      ring
    _ ≤ 4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (q.1 0 j) (Real.sqrt 2 * w0) *
        scaledBracketBump 2 (q.1 1 j) (Real.sqrt 2 * w1) :=
      scratch_caseTwo_u1_occurrence w0 w1 lam (q.1 0 j) (q.1 1 j)
        hlam ht0 ht1 hscale
    _ = 4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (q.1 0 j)
          (W q.2 (w0 - w1, w0 + w1)).1 *
        scaledBracketBump 2 (q.1 1 j)
          (W q.2 (w0 - w1, w0 + w1)).2 := by
      rw [hWbase0, hWbase1]
end Auto.aux_caseTwo
