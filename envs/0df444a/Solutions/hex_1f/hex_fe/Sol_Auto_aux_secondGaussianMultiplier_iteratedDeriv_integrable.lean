-- Prove2me | solution 1 for Auto.aux_secondGaussianMultiplier_iteratedDeriv_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:08:57.041657+00:00
-- url     : https://prove2.me/submissions/24122b66-a38f-4dd3-bfa1-7c9850d98c4f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a4.hex_ab.Thm_Auto_aux_integrable_iteratedDeriv_of_contDiff_compactSupport
public import Theorems.hex_35.hex_fa.Thm_Auto_aux_secondGaussianMultiplier_contDiff
public import Theorems.hex_8e.hex_b9.Thm_Auto_aux_secondGaussianMultiplier_hasCompactSupport

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (phiHat : ℝ → ℂ)
    (mu lambda t nu : ℝ) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (ht : Real.sqrt 3 / 2 ≤ t)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) :
    Integrable (iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu)) := by
  have hlambdaPos : 0 < lambda := hmu.trans_le hmulambda
  exact aux_integrable_iteratedDeriv_of_contDiff_compactSupport N N
    (secondGaussianMultiplier phiHat mu lambda t nu)
    (aux_secondGaussianMultiplier_contDiff N phiHat mu lambda t nu hmu hmulambda hlambda ht
      hplateau hphi)
    (aux_secondGaussianMultiplier_hasCompactSupport phiHat mu lambda t nu hlambdaPos.ne' hsupp)
    le_rfl
end Auto
