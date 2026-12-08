-- Prove2me | solution 2 for Auto.thetaTildeSchwartz_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:25.075478+00:00
-- url     : https://prove2.me/submissions/fec72390-cbaf-4dd3-b845-f563936489ed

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
theorem solution (b : windowBasedBumpFunctions) (x : ℝ) :
    thetaTildeSchwartz b x = windowBasedBumpFunctions.thetaTilde b x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold thetaTildeSchwartz; try unfold windowBasedBumpFunctions.thetaTilde; first | rfl | simp_all | ring | omega | grind | aesop)
