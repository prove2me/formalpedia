-- Prove2me | solution 2 for Auto.aux_mainTwisted_rpow_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:55:55.705402+00:00
-- url     : https://prove2.me/submissions/d12e78ab-46b6-4dc8-aea5-dbb6635ea9bd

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
    (ENNReal.ofReal (Real.rpow 2 ((q : ℝ) / 4)))⁻¹ =
      ENNReal.ofReal (Real.rpow 2 (-((q : ℝ) / 4))) := by
  rw [show Real.rpow 2 (-((q : ℝ) / 4)) =
      (Real.rpow 2 ((q : ℝ) / 4))⁻¹ by
        exact Real.rpow_neg (by norm_num) _]
  exact (ENNReal.ofReal_inv_of_pos
    (Real.rpow_pos_of_pos (by norm_num) ((q : ℝ) / 4))).symm
end Auto
