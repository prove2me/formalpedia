-- Prove2me | solution 1 for Auto.aux_phiThree.icoC_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:39:04.079945+00:00
-- url     : https://prove2.me/submissions/69c0094e-b514-472f-a195-4b709ab1dcc8

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (q : ℕ) :
    ∫ x : ℝ, |x| ^ q * ‖icoC x‖ = 1 / (q + 1 : ℝ) := by
  rw [show (fun x : ℝ => |x| ^ q * ‖icoC x‖) =
      Set.indicator (Set.Ico (0 : ℝ) 1) (fun x => |x| ^ q) by
        funext x
        by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;>
          simp [icoC, aux_indicator, hx]
    , MeasureTheory.integral_indicator measurableSet_Ico]
  rw [← MeasureTheory.integral_Icc_eq_integral_Ico]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    ∫ x : ℝ in (0 : ℝ)..1, |x| ^ q = ∫ x : ℝ in (0 : ℝ)..1, x ^ q := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
        simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
      change |x| ^ q = x ^ q
      rw [abs_of_nonneg hx'.1]
    _ = 1 / (q + 1 : ℝ) := by
      rw [integral_pow]
      norm_num
end Auto.aux_phiThree
