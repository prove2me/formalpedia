-- Prove2me | solution 1 for SYK.GaussianChaos.coordDeriv_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:43.132219+00:00
-- url     : https://prove2.me/submissions/688eec36-186e-47f1-83ad-bf3c27c774a2

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_7a.hex_34.Thm_SYK_GaussianChaos_coordDeriv_eq_fderiv
public import Theorems.hex_64.hex_2a.Thm_SYK_GaussianChaos_contDiff_coordDeriv_succ

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (i j : ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    coordDeriv i (coordDeriv j f) = coordDeriv j (coordDeriv i f) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he (k : ι) : coordDeriv k f = fun g => fderiv ℝ f g (Pi.single k 1) :=
    funext (coordDeriv_eq_fderiv k hf1)
  funext g
  rw [coordDeriv_eq_fderiv i (contDiff_coordDeriv_succ j 1 hf),
    coordDeriv_eq_fderiv j (contDiff_coordDeriv_succ i 1 hf), he i, he j]
  simp only [fderiv_clm_apply (hd.differentiable (by norm_num) g)
    (differentiableAt_const _), fderiv_const_apply, add_apply,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
end SYK.GaussianChaos
