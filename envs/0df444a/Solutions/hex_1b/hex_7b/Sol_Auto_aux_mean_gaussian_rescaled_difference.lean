-- Prove2me | solution 1 for Auto.aux_mean_gaussian_rescaled_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:45:06.817479+00:00
-- url     : https://prove2.me/submissions/1fe27016-c21e-42c9-8aac-27087d76a960

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_54.hex_40.Thm_Auto_aux_mean_gaussian_base_difference
public import Theorems.hex_58.hex_7c.Thm_Auto_aux_mean_rescaled_difference

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (hN : 2 ≤ N)
    (c beta a : ℝ) (phiHat : ℝ → ℂ) (hc : 0 < c)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (ha : 0 < a)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (x y : ℝ) :
    ‖FourierTransformInv.fourierInv
        (fun xi : ℝ => gaussianBumpQuotient beta phiHat (a * xi)) (x + y) -
      FourierTransformInv.fourierInv
        (fun xi : ℝ => gaussianBumpQuotient beta phiHat (a * xi)) x‖ ≤
      C_meanValueBumpEstimate N *
        (c * aux_maxUpTo C_gaussianBumpEstimate N) *
        min 1 (2 * Real.pi * a⁻¹ * |y|) *
        (scaledBracketBump N a (x + y) + scaledBracketBump N a x) := by
  exact aux_mean_rescaled_difference N (gaussianBumpQuotient beta phiHat) a
    (C_meanValueBumpEstimate N * (c * aux_maxUpTo C_gaussianBumpEstimate N)) ha
    (fun u v => aux_mean_gaussian_base_difference N hN c beta phiHat hc hbeta0 hbeta1
      hphi hsupp hphiBound u v) x y
end Auto
