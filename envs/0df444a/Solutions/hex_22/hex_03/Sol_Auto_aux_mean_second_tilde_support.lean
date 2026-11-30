-- Prove2me | solution 1 for Auto.aux_mean_second_tilde_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:29:25.594702+00:00
-- url     : https://prove2.me/submissions/26a1c3b3-68b2-42d1-95ca-53014f4be232

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_de.hex_5e.Thm_Auto_aux_mean_tsupport_comp_two_subset

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (phiHat : ℝ → ℂ) (mu lambda t nu : ℝ)
    (hlambda : lambda = 1 / 2)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) :
    tsupport (fun xi : ℝ => secondGaussianMultiplier phiHat mu lambda t nu (2 * xi)) ⊆
      Set.Icc (-1 : ℝ) 1 := by
  change tsupport (fun xi : ℝ =>
    aux_secondGaussianQ phiHat mu lambda (2 * xi) * aux_secondGaussianS t nu (2 * xi)) ⊆
      Set.Icc (-1 : ℝ) 1
  refine tsupport_mul_subset_left.trans ?_
  change tsupport (fun xi : ℝ =>
    (((Auto.gaussian (mu * (2 * xi)))⁻¹ : ℝ) : ℂ) *
      (phiHat (lambda * (2 * xi)) - phiHat (2 * xi))) ⊆ Set.Icc (-1 : ℝ) 1
  refine tsupport_mul_subset_right.trans ?_
  refine (tsupport_sub _ _).trans ?_
  apply Set.union_subset
  · have heq : (fun xi : ℝ => phiHat (lambda * (2 * xi))) = phiHat := by
      funext xi
      rw [hlambda]
      congr 1
      ring
    rw [heq]
    exact hsupp
  · exact (aux_mean_tsupport_comp_two_subset phiHat hsupp).trans (by
      intro xi hxi
      constructor <;> linarith [hxi.1, hxi.2])
end Auto
