-- Prove2me | solution 1 for Auto.aux_secondGaussianMultiplier_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:04:06.701727+00:00
-- url     : https://prove2.me/submissions/5a6c4eff-1099-4d1b-976f-a3b9f546fd7a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_a4.hex_01.Thm_Auto_aux_secondGaussianQ_contDiff
public import Theorems.hex_98.hex_04.Thm_Auto_aux_secondGaussianS_contDiffAt
public import Theorems.hex_18.hex_59.Thm_Auto_aux_secondGaussianMultiplier_eq_zero_of_abs_lt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (phiHat : ℝ → ℂ) (mu lambda t nu : ℝ)
    (hmu : 0 < mu) (hmulambda : mu ≤ lambda) (hlambda : lambda ≤ 1 / 2)
    (ht : Real.sqrt 3 / 2 ≤ t)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat) :
    ContDiff ℝ N (secondGaussianMultiplier phiHat mu lambda t nu) := by
  have hlambda0 : 0 ≤ lambda := hmu.le.trans hmulambda
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hzero : ContDiffAt ℝ N (fun _ : ℝ => (0 : ℂ)) 0 := contDiffAt_const
    exact hzero.congr_of_eventuallyEq (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))] with y hy
      have hy' : |y| < 1 / 2 := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        simpa using hy
      exact aux_secondGaussianMultiplier_eq_zero_of_abs_lt phiHat mu lambda t nu hlambda0 hlambda
        hplateau hy')
  · exact (aux_secondGaussianQ_contDiff N phiHat mu lambda hphi).contDiffAt.mul
      (aux_secondGaussianS_contDiffAt N t nu x ht hx)
end Auto
