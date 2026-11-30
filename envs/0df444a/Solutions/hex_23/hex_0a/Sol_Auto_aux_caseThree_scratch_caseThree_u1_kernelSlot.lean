-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_u1_kernelSlot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:19.388384+00:00
-- url     : https://prove2.me/submissions/21cfd642-b24a-4e2e-a222-aa15e7451c83

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_84.hex_65.Thm_Auto_aux_caseThree_scratch_caseThree_u1_oneSlot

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
    (v : RealPlane) (lam : ℝ) (hqu : q.2 = 1)
    (hq₀ : SpacedSequence (q.1 0)) (hq₁ : SpacedSequence (q.1 1))
    (hlam : 0 < lam) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
      2 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (max lam (q.1 0 j)) (W 1 v).1 *
        scaledBracketBump 2 (q.1 1 j) (W 1 v).2 := by
  let w0 : ℝ := (v.1 + v.2) / 2
  let w1 : ℝ := (v.2 - v.1) / 2
  let c : ℝ := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have ht0 : 0 < q.1 0 j := (hq₀ j).1
  have ht1 : 0 < q.1 1 j := (hq₁ j).1
  have hfirst (p : ℝ) :
      (W q.2 (v.1 - p, v.2 - p)).1 = c * (w0 - p) := by
    rw [hqu]
    simp only [W, Fin.isValue]
    apply (div_eq_iff hc.ne').2
    have hsquare : c ^ 2 = 2 := by
      dsimp [c]
      norm_num
    dsimp [w0]
    calc
      (v.1 - p) + (v.2 - p) = 2 * ((v.1 + v.2) / 2 - p) := by ring
      _ = c ^ 2 * ((v.1 + v.2) / 2 - p) := by rw [hsquare]
      _ = (c * ((v.1 + v.2) / 2 - p)) * c := by ring
  have hsecond (p : ℝ) :
      (W q.2 (v.1 - p, v.2 - p)).2 = c * w1 := by
    rw [hqu]
    simp only [W, Fin.isValue]
    apply (div_eq_iff hc.ne').2
    have hsquare : c ^ 2 = 2 := by
      dsimp [c]
      norm_num
    dsimp [w1]
    calc
      -(v.1 - p) + (v.2 - p) = 2 * ((v.2 - v.1) / 2) := by ring
      _ = c ^ 2 * ((v.2 - v.1) / 2) := by rw [hsquare]
      _ = (c * ((v.2 - v.1) / 2)) * c := by ring
  have hVfirst : (W 1 v).1 = c * w0 := by
    rw [show (1 : Fin 2) = q.2 by rw [hqu]]
    simpa using hfirst 0
  have hVsecond : (W 1 v).2 = c * w1 := by
    rw [show (1 : Fin 2) = q.2 by rw [hqu]]
    simpa using hsecond 0
  have hraw := scratch_caseThree_u1_oneSlot w0 w1 lam (q.1 0 j) (q.1 1 j)
    hlam ht0 ht1
  have hmain :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
        2 * C_twoBumpEstimate 2 2 *
          scaledBracketBump 2 (max lam (q.1 0 j)) (c * w0) *
          scaledBracketBump 2 (q.1 1 j) (c * w1) := by
    calc
      (∫ p : ℝ, scaledBracketBump 2 lam p *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) =
          ∫ p : ℝ, scaledBracketBump 2 lam p *
            scaledBracketBump 2 (q.1 0 j) (c * (w0 - p)) *
            scaledBracketBump 2 (q.1 1 j) (c * w1) := by
        apply integral_congr_ae
        filter_upwards [] with p
        rw [aux_kernelBracketProduct, hfirst, hsecond]
        ring
      _ ≤ _ := hraw
  simpa [hVfirst, hVsecond] using hmain
end Auto.aux_caseThree
