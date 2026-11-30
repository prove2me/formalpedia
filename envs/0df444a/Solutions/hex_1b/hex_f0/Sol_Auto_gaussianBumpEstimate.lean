-- Prove2me | solution 1 for Auto.gaussianBumpEstimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:09.022181+00:00
-- url     : https://prove2.me/submissions/11a1e715-d42a-4f63-85b5-32e102530c4c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_93.hex_74.Thm_Auto_aux_gaussianBumpEstimate_contDiff
public import Theorems.hex_cb.hex_86.Thm_Auto_aux_gaussianBumpEstimate_eLpNorm

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (N : ℕ) (phiHat : ℝ → ℂ)
    (hc : 0 < c) (mu : ℝ) (hmu : 0 < mu) (hmuOne : mu ≤ 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    ContDiff ℝ N (gaussianBumpQuotient mu phiHat) ∧
    eLpNorm (fun xi : ℝ => ((2 * Real.pi)⁻¹ : ℝ) ^ N •
      iteratedDeriv N (gaussianBumpQuotient mu phiHat) xi) ⊤ volume ≤
      ENNReal.ofReal (c * C_gaussianBumpEstimate N) := by
  constructor
  · exact aux_gaussianBumpEstimate_contDiff N mu phiHat hphi
  · exact aux_gaussianBumpEstimate_eLpNorm N c mu phiHat hc.le hmu.le hmuOne hphi hsupp
      hphiBound
end Auto
