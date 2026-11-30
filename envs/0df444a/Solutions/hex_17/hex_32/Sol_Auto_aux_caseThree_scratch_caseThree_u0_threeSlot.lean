-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_u0_threeSlot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:07.541422+00:00
-- url     : https://prove2.me/submissions/3eb2b5a5-c290-48cf-8860-7fcd0254e08c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0a.hex_ec.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_neg
public import Theorems.hex_54.hex_7e.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_scaledBracketBump_neg
public import Theorems.hex_6a.hex_cb.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_orthogonal_split
public import Theorems.hex_41.hex_e8.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_u0_threeBump_raw
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution (q : SequencePair × Fin 2) (j : ℤ)
    (v : RealPlane) (lam : ℝ) (hqu : q.2 = 0)
    (hq₀ : SpacedSequence (q.1 0)) (hq₁ : SpacedSequence (q.1 1))
    (hlam : 0 < lam) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
      9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        (scaledBracketBump 2 (q.1 0 j) v.1 *
            scaledBracketBump 2 (max lam (q.1 1 j)) v.2 +
          scaledBracketBump 2 lam v.1 *
            scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
          scaledBracketBump 2 lam (W 1 v).1 *
            scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) (W 1 v).2) := by
  have ht₀ : 0 < q.1 0 j := (hq₀ j).1
  have ht₁ : 0 < q.1 1 j := (hq₁ j).1
  let A : ℝ := scaledBracketBump 2 (q.1 0 j) v.1 *
    scaledBracketBump 2 (max lam (q.1 1 j)) v.2
  let B : ℝ := scaledBracketBump 2 lam v.1 *
    scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2
  let C : ℝ := scaledBracketBump 2 lam ((v.1 + v.2) / Real.sqrt 2) *
    scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) ((v.1 - v.2) / Real.sqrt 2)
  let Braw : ℝ := scaledBracketBump 2 lam v.1 *
    scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) (v.1 - v.2)
  have hD : 0 ≤ C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde, C_twoBumpEstimate,
      Real.rpow_natCast]
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (aux_scaledBracketBump_nonneg 2 ht₀ _)
      (aux_scaledBracketBump_nonneg 2 (lt_max_of_lt_right ht₁) _)
  have hraw := aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_u0_threeBump_raw
    v.1 v.2 lam (q.1 0 j) (q.1 1 j) hlam ht₀ ht₁
  have hraw' :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        scaledBracketBump 2 (q.1 0 j) (v.1 - p) *
          scaledBracketBump 2 (q.1 1 j) (v.2 - p)) ≤
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + Braw) := by
    simpa [A, Braw] using hraw
  have hsplit := aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_orthogonal_split
    v.1 v.2 lam (max (q.1 0 j) (q.1 1 j)) hlam (lt_max_of_lt_left ht₀)
  have hsplit' : Braw ≤ 9 * (B + C) := by
    simpa [Braw, B, C] using hsplit
  have hsum : A + Braw ≤ 9 * (A + B + C) := by
    calc
      A + Braw = Braw + A := by ring
      _ ≤ 9 * (B + C) + A := by
        simpa [add_comm] using add_le_add_right hsplit' A
      _ = A + 9 * (B + C) := by ring
      _ ≤ 9 * (A + B + C) := by nlinarith [hA]
  have htriple :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        scaledBracketBump 2 (q.1 0 j) (v.1 - p) *
          scaledBracketBump 2 (q.1 1 j) (v.2 - p)) ≤
        9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + B + C) := by
    calc
      (∫ p : ℝ, scaledBracketBump 2 lam p *
          scaledBracketBump 2 (q.1 0 j) (v.1 - p) *
            scaledBracketBump 2 (q.1 1 j) (v.2 - p)) ≤
          C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + Braw) := hraw'
      _ ≤ C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (9 * (A + B + C)) :=
        mul_le_mul_of_nonneg_left hsum hD
      _ = 9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + B + C) := by
        ring
  have hmain :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
        9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 * (A + B + C) := by
    simpa [aux_kernelBracketProduct, hqu, W, mul_assoc] using htriple
  have hneg : (-v.1 + v.2) / Real.sqrt 2 = -((v.1 - v.2) / Real.sqrt 2) := by
    ring
  simpa [A, B, C, W, hneg,
    aux_caseTwo.ScratchCase2Fourier.scratch_scaledBracketBump_neg] using hmain
end Auto.aux_caseThree
