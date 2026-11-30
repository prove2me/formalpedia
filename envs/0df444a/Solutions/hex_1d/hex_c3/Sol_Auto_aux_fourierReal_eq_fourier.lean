-- Prove2me | solution 1 for Auto.aux_fourierReal_eq_fourier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:13:52.912734+00:00
-- url     : https://prove2.me/submissions/f9c41af4-d612-4416-b5a3-bd3791926307

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f : ℝ → ℝ) (ξ : ℝ) :
    aux_fourierReal f ξ = FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) ξ := by
  rw [aux_fourierReal, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul]
  have hExp : -((2 : ℂ) * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hExp]
  ring
end Auto
