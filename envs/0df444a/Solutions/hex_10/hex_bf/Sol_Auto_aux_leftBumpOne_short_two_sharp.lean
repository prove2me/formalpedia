-- Prove2me | solution 1 for Auto.aux_leftBumpOne_short_two_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:51:52.469896+00:00
-- url     : https://prove2.me/submissions/b985d29e-3099-47fc-b963-8e2effd4be4e

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_eb.hex_3a.Thm_Auto_aux_leftBumpOne_whitney_sharp
public import Theorems.hex_5f.hex_2b.Thm_Auto_aux_leftBumpOne_short_two_aux_le
public import Theorems.hex_2a.hex_2a.Thm_Auto_constantOffCenterBump


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_leftBumpOneShortTwo n <
      (185801 / 262144 : ℝ) * (2 : ℝ) ^ 630 := by
  have hW := aux_leftBumpOne_whitney_sharp hn
  have hAux := aux_leftBumpOne_short_two_aux_le
  have hO := constantOffCenterBump
  have hOnonneg : 0 ≤ C_thetaTOffcenter := by
    norm_num [C_thetaTOffcenter]
  have hOpos : 0 < C_thetaTOffcenter := by
    norm_num [C_thetaTOffcenter]
  have hAuxpos : 0 < C_leftBumpOneShortTwoAuxiliary := by
    unfold C_leftBumpOneShortTwoAuxiliary
    exact lt_of_lt_of_le
      (by norm_num [C_thetaPrimitive, Auto.C_uniPair])
      (le_max_left _ _)
  unfold C_leftBumpOneShortTwo
  calc
    (2 : ℝ) ^ 4 * C_inductPositiveTermsReductionWhitney n * C_thetaTOffcenter *
        C_leftBumpOneShortTwoAuxiliary ^ 2 <
      (2 : ℝ) ^ 4 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) * C_thetaTOffcenter *
        C_leftBumpOneShortTwoAuxiliary ^ 2 := by
          gcongr
    _ ≤ (2 : ℝ) ^ 4 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) * C_thetaTOffcenter *
        ((2 : ℝ) ^ 31) ^ 2 := by
          gcongr
    _ ≤ (2 : ℝ) ^ 4 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) * 133 *
        ((2 : ℝ) ^ 31) ^ 2 := by
          gcongr
    _ = (185801 / 262144 : ℝ) * (2 : ℝ) ^ 630 := by
      rw [show ((2 : ℝ) ^ 31) ^ 2 = (2 : ℝ) ^ 62 by rw [← pow_mul]]
      calc
        (2 : ℝ) ^ 4 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) * 133 *
            (2 : ℝ) ^ 62 =
            (185801 / 262144 : ℝ) *
              ((2 : ℝ) ^ 11 * (2 : ℝ) ^ 557 * (2 : ℝ) ^ 62) := by
                set_option exponentiation.threshold 1000 in
                  norm_num
        _ = (185801 / 262144 : ℝ) * (2 : ℝ) ^ 630 := by
          rw [← pow_add, ← pow_add]
end Auto
