-- Prove2me | solution 1 for Auto.aux_phiJ_diagMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:43.487339+00:00
-- url     : https://prove2.me/submissions/1792afbc-e04f-46a7-a182-4035dc0d0c90

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (xi : ℝ) :
    aux_phiJ_diagMap xi = WithLp.toLp 2 ![xi, -xi] := by
  ext i
  fin_cases i <;> simp [aux_phiJ_diagMap, EuclideanSpace.equiv]
end Auto
