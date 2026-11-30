-- Prove2me | solution 1 for Auto.secondGaussianEstimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:38:37.055615+00:00
-- url     : https://prove2.me/submissions/c64bb33f-ddc0-447f-a394-6faf94d785b0

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_35.hex_fa.Thm_Auto_aux_secondGaussianMultiplier_contDiff
public import Theorems.hex_13.hex_a0.Thm_Auto_aux_secondGaussianMultiplier_l1_bound
public import Theorems.hex_ad.hex_a5.Thm_Auto_aux_secondGaussianMultiplier_linf_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (N : ℕ) (phi phiHat : ℝ → ℂ)
    (_hphiW0 : MemW0 phi) (_hphiHat : phiHat = FourierTransform.fourier phi)
    (hc : 0 < c) (mu lambda t nu : ℝ) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (ht : Real.sqrt 3 / 2 ≤ t)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    ContDiff ℝ N (secondGaussianMultiplier phiHat mu lambda t nu) ∧
      ((2 * Real.pi)⁻¹ : ℝ) ^ N *
        max (∫ xi : ℝ, ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖)
          (sSup (Set.range fun xi : ℝ =>
            ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖)) ≤
      c * C_secondGaussianEstimate N := by
  constructor
  · exact aux_secondGaussianMultiplier_contDiff N phiHat mu lambda t nu hmu hmulambda hlambda ht
      hplateau hphi
  · rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le
      (aux_secondGaussianMultiplier_l1_bound N c phiHat mu lambda t nu hc.le hmu hmulambda
        hlambda ht hnu hplateau hphi hsupp hphiBound)
      (aux_secondGaussianMultiplier_linf_bound N c phiHat mu lambda t nu hc.le hmu hmulambda
        hlambda ht hnu hplateau hphi hsupp hphiBound)
end Auto
