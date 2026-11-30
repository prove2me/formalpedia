-- Prove2me | solution 1 for Auto.aux_secondGaussianS_real_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:00:00.27513+00:00
-- url     : https://prove2.me/submissions/152a556c-f52e-4806-9022-d2e817e82696

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d8.hex_28.Thm_Auto_aux_gaussian_contDiff


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (t nu x : ℝ)
    (ht : Real.sqrt 3 / 2 ≤ t) (hx : x ≠ 0) :
    ContDiffAt ℝ N (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu - 1) x := by
  have htpos : 0 < t := by
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have htx : t * x ≠ 0 := mul_ne_zero htpos.ne' hx
  have hgauss_lt : Auto.gaussian (t * x) < 1 := by
    have hneg : -Real.pi * (t * x) ^ 2 < 0 := by
      nlinarith [Real.pi_pos, sq_pos_of_ne_zero htx]
    simpa [Auto.gaussian, Auto.gaussian] using (Real.exp_lt_exp.mpr hneg)
  have hrad : 1 - Auto.gaussian (t * x) ≠ 0 :=
    ne_of_gt (sub_pos.mpr hgauss_lt)
  have haff : ContDiffAt ℝ N (fun y : ℝ => 1 - Auto.gaussian (t * y)) x := by
    have hlin : ContDiff ℝ N (fun y : ℝ => t * y) := by fun_prop
    have hgauss : ContDiff ℝ N Auto.gaussian :=
      aux_gaussian_contDiff.of_le (by
        exact_mod_cast (show (N : ℕ∞) ≤ ⊤ by exact le_top))
    exact contDiffAt_const.sub (by
      simpa [Function.comp_def] using (hgauss.comp hlin).contDiffAt)
  have hrpow : ContDiffAt ℝ N (fun z : ℝ => z ^ nu)
      (1 - Auto.gaussian (t * x)) :=
    Real.contDiffAt_rpow_const_of_ne hrad
  exact (hrpow.comp x haff).sub contDiffAt_const
end Auto
