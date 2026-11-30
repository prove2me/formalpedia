-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_normalizer_dominates_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:51.354146+00:00
-- url     : https://prove2.me/submissions/a096156a-e4f1-46ec-950a-4c6f733b1c15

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
namespace Auto
theorem _root_.solution :
    8 * (64 * ((2 : ℝ) ^ 14 * C_uniPair)) ^ 2 ≤
      16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter := by
  have haux : C_thetaPrimitive 2 ≤ C_leftBumpOneShortTwoAuxiliary := by
    unfold C_leftBumpOneShortTwoAuxiliary
    exact le_max_left _ _
  have hprim : C_thetaPrimitive 2 = (2 : ℝ) ^ 16 * C_uniPair := by
    norm_num [C_thetaPrimitive]
  have hmain : 8 * (64 * ((2 : ℝ) ^ 14 * C_uniPair)) ^ 2 ≤
      16 * (C_thetaPrimitive 2) ^ 2 * C_thetaTOffcenter := by
    rw [hprim]
    norm_num [C_thetaTOffcenter, C_uniPair]
  have hprimnonneg : 0 ≤ C_thetaPrimitive 2 := by
    norm_num [C_thetaPrimitive, C_uniPair]
  have hcoff : 0 ≤ C_thetaTOffcenter := by
    norm_num [C_thetaTOffcenter]
  calc
    8 * (64 * ((2 : ℝ) ^ 14 * C_uniPair)) ^ 2 ≤
        16 * (C_thetaPrimitive 2) ^ 2 * C_thetaTOffcenter := hmain
    _ ≤ 16 * C_leftBumpOneShortTwoAuxiliary ^ 2 * C_thetaTOffcenter := by
      gcongr
end Auto
