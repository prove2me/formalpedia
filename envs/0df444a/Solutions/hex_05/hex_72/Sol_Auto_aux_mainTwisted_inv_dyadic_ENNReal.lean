-- Prove2me | solution 1 for Auto.aux_mainTwisted_inv_dyadic_ENNReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:16:17.72173+00:00
-- url     : https://prove2.me/submissions/27ced740-67b8-4b22-a490-611bb55800b6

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
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution (q : ℕ) :
    (ENNReal.ofReal ((2 : ℝ) ^ q))⁻¹ = ENNReal.ofReal ((1 / 2 : ℝ) ^ q) := by
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  rw [← inv_pow]
  norm_num
end Auto
