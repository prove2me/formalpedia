-- Prove2me | solution 1 for Auto.aux_phiThreeSmall.C_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:50:32.889133+00:00
-- url     : https://prove2.me/submissions/030eded1-aac9-4602-8ab5-faffa390df56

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
open Auto.aux_phiThreeSmall
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeSmall
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Function.support (C b) ⊆ aux_frequencyAnnulus := by
  exact bumpBasic b |>.1
end Auto.aux_phiThreeSmall
