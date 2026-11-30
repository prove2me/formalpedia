-- Prove2me | solution 1 for Auto.constantLeftBumpOneShortTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:28:03.343557+00:00
-- url     : https://prove2.me/submissions/a2e7d34f-eeba-42ad-9122-c30b391f73e1

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b9.hex_bb.Thm_Auto_constantThetaDecay
public import Theorems.hex_a8.hex_1c.Thm_Auto_constantThetaPrimitive
public import Theorems.hex_37.hex_c1.Thm_Auto_constantWhitneyGapReduction


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_leftBumpOneShortTwo n < (2 : ℝ) ^ 630 := by
  have hWhitney : C_inductPositiveTermsReductionWhitney n <
      (1397 / 2048 : ℝ) * (2 : ℝ) ^ 557 := by
    unfold C_inductPositiveTermsReductionWhitney
    calc
      11 * C_inductPositiveTermsReductionWhitneyGap n <
          11 * ((127 / 128 : ℝ) * (2 : ℝ) ^ 553) :=
        mul_lt_mul_of_pos_left (constantWhitneyGapReduction hn) (by norm_num)
      _ = (1397 / 2048 : ℝ) * ((2 : ℝ) ^ 4 * (2 : ℝ) ^ 553) := by
        norm_num
        set_option exponentiation.threshold 1000 in
          ring
      _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 557 := by
        rw [← pow_add]
  have hprim : C_thetaPrimitive 2 ≤ (2 : ℝ) ^ 31 := by
    exact (constantThetaPrimitive 2 (by norm_num) (by norm_num [N_uniPair])).2
  have hdecayTwo : C_thetaDecay 2 ≤ (2 : ℝ) ^ 21 := by
    simpa using constantThetaDecay 2 (by norm_num) (by norm_num)
  have hdecayThree : C_thetaDecay 3 ≤ (2 : ℝ) ^ 23 := by
    simpa using constantThetaDecay 3 (by norm_num) (by norm_num)
  have hdecayTwo' : C_thetaDecay 2 ≤ (2 : ℝ) ^ 31 :=
    hdecayTwo.trans (by norm_num)
  have hdecayThree' : C_thetaDecay 3 ≤ (2 : ℝ) ^ 31 :=
    hdecayThree.trans (by norm_num)
  have haux : C_leftBumpOneShortTwoAuxiliary ≤ (2 : ℝ) ^ 31 := by
    unfold C_leftBumpOneShortTwoAuxiliary
    exact max_le hprim (max_le hdecayTwo' hdecayThree')
  have hauxpos : 0 < C_leftBumpOneShortTwoAuxiliary := by
    unfold C_leftBumpOneShortTwoAuxiliary
    have hprimpos : 0 < C_thetaPrimitive 2 := by
      norm_num [C_thetaPrimitive, C_uniPair]
    exact hprimpos.trans_le (le_max_left _ _)
  have hfacpos : 0 < (2 : ℝ) ^ 4 * C_thetaTOffcenter *
      C_leftBumpOneShortTwoAuxiliary ^ 2 := by
    exact mul_pos
      (mul_pos (by positivity) (by norm_num [C_thetaTOffcenter]))
      (sq_pos_of_pos hauxpos)
  unfold C_leftBumpOneShortTwo
  calc
    (2 : ℝ) ^ 4 * C_inductPositiveTermsReductionWhitney n * C_thetaTOffcenter *
        C_leftBumpOneShortTwoAuxiliary ^ 2 =
        ((2 : ℝ) ^ 4 * C_thetaTOffcenter * C_leftBumpOneShortTwoAuxiliary ^ 2) *
          C_inductPositiveTermsReductionWhitney n := by ring
    _ < ((2 : ℝ) ^ 4 * C_thetaTOffcenter * C_leftBumpOneShortTwoAuxiliary ^ 2) *
        ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) :=
      mul_lt_mul_of_pos_left hWhitney hfacpos
    _ ≤ ((2 : ℝ) ^ 4 * C_thetaTOffcenter * ((2 : ℝ) ^ 31) ^ 2) *
        ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) := by
      gcongr
      norm_num [C_thetaTOffcenter]
    _ = (185801 / 262144 : ℝ) * (2 : ℝ) ^ 630 := by
      have hpow : (2 : ℝ) ^ 4 * ((2 : ℝ) ^ 31) ^ 2 * (2 : ℝ) ^ 557 =
          (2 : ℝ) ^ 623 := by
        rw [← pow_mul, ← pow_add, ← pow_add]
      have hpow630 : (2 : ℝ) ^ 630 = (2 : ℝ) ^ 7 * (2 : ℝ) ^ 623 := by
        rw [← pow_add]
      rw [hpow630, ← hpow]
      norm_num [C_thetaTOffcenter]
      set_option exponentiation.threshold 1000 in
        ring
    _ < (2 : ℝ) ^ 630 := by
      calc
        (185801 / 262144 : ℝ) * (2 : ℝ) ^ 630 <
            1 * (2 : ℝ) ^ 630 :=
          mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ 630 := by
          set_option exponentiation.threshold 1000 in
            ring
end Auto
