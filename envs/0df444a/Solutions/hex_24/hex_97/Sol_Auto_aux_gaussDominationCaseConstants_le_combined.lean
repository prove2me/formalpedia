-- Prove2me | solution 1 for Auto.aux_gaussDominationCaseConstants_le_combined
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:32.386774+00:00
-- url     : https://prove2.me/submissions/db51bb96-ea19-449d-bcad-326b873d27c5

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_38.hex_16.Thm_Auto_aux_gaussDominationCase1_lt_two_pow_117
public import Theorems.hex_49.hex_08.Thm_Auto_aux_gaussDominationCase2_lt_two_pow_153
public import Theorems.hex_24.hex_86.Thm_Auto_aux_gaussDominationCase3_lt_two_pow_110

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    max C_gaussDominationCase1 (max C_gaussDominationCase2 C_gaussDominationCase3) ≤
      C_gaussianDominationCombined := by
  unfold C_gaussianDominationCombined
  apply max_le
  · exact aux_gaussDominationCase1_lt_two_pow_117.le.trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · apply max_le
    · exact aux_gaussDominationCase2_lt_two_pow_153.le
    · exact aux_gaussDominationCase3_lt_two_pow_110.le.trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
end Auto
