-- Prove2me | solution 1 for Auto.aux_secondGaussianMultiplier_eq_zero_of_abs_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:54:05.830025+00:00
-- url     : https://prove2.me/submissions/53e66e4e-de20-4c60-b00b-29b7b248daec

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (phiHat : ℝ → ℂ)
    (mu lambda t nu : ℝ) (hlambda0 : 0 ≤ lambda) (hlambda : lambda ≤ 1 / 2)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    {xi : ℝ} (hxi : |xi| < 1 / 2) :
    secondGaussianMultiplier phiHat mu lambda t nu xi = 0 := by
  have hxiIcc : xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [abs_lt] at hxi
    exact ⟨hxi.1.le, hxi.2.le⟩
  have hscaledAbs : |lambda * xi| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hlambda0]
    have hxiLe : |xi| ≤ 1 / 2 := hxi.le
    calc
      lambda * |xi| ≤ lambda * (1 / 2) :=
        mul_le_mul_of_nonneg_left hxiLe hlambda0
      _ ≤ 1 / 2 := by nlinarith
  have hscaledIcc : lambda * xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    exact abs_le.mp hscaledAbs
  rw [secondGaussianMultiplier, Pi.mul_apply, aux_secondGaussianQ,
    hplateau (lambda * xi) hscaledIcc, hplateau xi hxiIcc, sub_self, mul_zero]
  simp
end Auto
