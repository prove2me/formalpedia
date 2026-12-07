-- Prove2me | solution 2 for Auto.aux_leftBumpOne_T_eq_tBump
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:51.024816+00:00
-- url     : https://prove2.me/submissions/f8e5519c-5bf1-4ec4-9560-fa840f179b61

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
theorem solution (phi : SchwartzMap ℝ ℝ) :
    Auto.aux_T (fun x : ℝ ↦ phi x) = aux_tBump phi := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
