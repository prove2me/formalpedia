-- Prove2me | solution 1 for Auto.aux_gaussian_wOne_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:33.174395+00:00
-- url     : https://prove2.me/submissions/4cd82430-af79-4036-888a-32c0745b6aed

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
theorem _root_.solution (a x : ℝ) :
    (Auto.gaussian
      (a * ((-x + -x) / Real.sqrt 2)) : ℂ) =
      (Auto.gaussian (Real.sqrt 2 * a * x) : ℂ) := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hroot : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have harg : a * ((-x + -x) / Real.sqrt 2) = -(Real.sqrt 2 * a * x) := by
    field_simp
    rw [hsqrt]
    ring
  rw [harg]
  simp [Auto.gaussian]
end Auto
