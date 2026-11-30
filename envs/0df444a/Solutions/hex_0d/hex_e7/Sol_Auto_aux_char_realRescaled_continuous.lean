-- Prove2me | solution 1 for Auto.aux_char_realRescaled_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:22:40.027055+00:00
-- url     : https://prove2.me/submissions/19144e67-c419-42ee-afbe-95574853a7cb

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
namespace Auto
theorem _root_.solution (t : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (aux_realRescaled t f) := by
  unfold aux_realRescaled
  fun_prop
end Auto
