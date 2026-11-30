-- Prove2me | solution 1 for Auto.thetaTOffcenter_lead
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:38:06.03695+00:00
-- url     : https://prove2.me/submissions/18ef6589-51ea-471f-b11f-5ef42475aa52

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (k : ℤ) :
    Real.rpow 2 ((k : ℝ) / 2) =
      Real.rpow ((2 : ℝ) ^ (-k)) (-(1 / 2 : ℝ)) := by
  calc
    Real.rpow 2 ((k : ℝ) / 2) =
        Real.rpow 2 ((((-k : ℤ) : ℝ) * (-(1 / 2 : ℝ)))) := by
      congr 1
      push_cast
      ring
    _ = Real.rpow ((2 : ℝ) ^ (-k)) (-(1 / 2 : ℝ)) := by
      simpa using (Real.rpow_intCast_mul (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
        (-k) (-(1 / 2 : ℝ)))
end Auto
