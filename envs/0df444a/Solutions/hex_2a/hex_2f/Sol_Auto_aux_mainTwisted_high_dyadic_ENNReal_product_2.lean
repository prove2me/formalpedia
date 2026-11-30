-- Prove2me | solution 2 for Auto.aux_mainTwisted_high_dyadic_ENNReal_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:55:49.195297+00:00
-- url     : https://prove2.me/submissions/8bb91c0d-08b8-467a-9940-2bb78daf4e10

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_8a.hex_95.Thm_Auto_aux_mainTwisted_high_dyadic_product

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
theorem _root_.solution (C : ℝ) (q : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ q) *
      ENNReal.ofReal (C * (2 : ℝ) ^ (-2 * ((q + 1 : ℕ) : ℤ))) =
      ENNReal.ofReal ((C / 4) * (1 / 2 : ℝ) ^ q) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    (2 : ℝ) ^ q * (C * (2 : ℝ) ^ (-2 * ((q + 1 : ℕ) : ℤ))) =
        C * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-2 * ((q + 1 : ℕ) : ℤ))) := by ring
    _ = C * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ q) := by
      rw [aux_mainTwisted_high_dyadic_product]
    _ = (C / 4) * (1 / 2 : ℝ) ^ q := by ring
end Auto
