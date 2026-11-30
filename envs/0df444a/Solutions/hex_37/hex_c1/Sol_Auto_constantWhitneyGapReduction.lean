-- Prove2me | solution 1 for Auto.constantWhitneyGapReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:14:36.06313+00:00
-- url     : https://prove2.me/submissions/e96bc0d3-a890-4e2d-a5a6-b96420e3f4d5

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_a9.hex_84.Thm_Auto_CincreaseDataReduction_nonneg
public import Theorems.hex_73.hex_c8.Thm_Auto_constantDiagonalBandReduction
public import Theorems.hex_b1.hex_c4.Thm_Auto_constantNonWhitneySkipReduction
public import Theorems.hex_70.hex_4e.Thm_Auto_constantPhiJProposition


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
set_option exponentiation.threshold 600
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_inductPositiveTermsReductionWhitneyGap n <
      (127 / 128 : ℝ) * (2 : ℝ) ^ 553 := by
  have hdiag_nonneg : 0 ≤ C_diagonalBandReduction := by
    unfold C_diagonalBandReduction
    exact add_nonneg
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) CincreaseDataReduction_nonneg)
  have hsum : C_uniPair ^ 2 + C_phiJProperties ^ 2 ≤
      (257 / 256 : ℝ) * (2 : ℝ) ^ 54 := by
    rw [constantPhiJProposition]
    norm_num [C_uniPair]
  have hcoef : (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) ≤
      (257 / 256 : ℝ) * (2 : ℝ) ^ 73 := by
    calc
      (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) ≤
          (2 : ℝ) ^ 19 * ((257 / 256 : ℝ) * (2 : ℝ) ^ 54) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (257 / 256 : ℝ) * (2 : ℝ) ^ 73 := by
        calc
          (2 : ℝ) ^ 19 * ((257 / 256 : ℝ) * (2 : ℝ) ^ 54) =
              (257 / 256 : ℝ) * ((2 : ℝ) ^ 19 * (2 : ℝ) ^ 54) := by ring
          _ = (257 / 256 : ℝ) * (2 : ℝ) ^ 73 := by
            rw [← pow_add]
  have hcoef_pos : 0 < (257 / 256 : ℝ) * (2 : ℝ) ^ 73 := by positivity
  have hsecond : (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) *
      C_diagonalBandReduction < (16191 / 16384 : ℝ) * (2 : ℝ) ^ 553 := by
    calc
      (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) *
          C_diagonalBandReduction ≤
          ((257 / 256 : ℝ) * (2 : ℝ) ^ 73) * C_diagonalBandReduction :=
        mul_le_mul_of_nonneg_right hcoef hdiag_nonneg
      _ < ((257 / 256 : ℝ) * (2 : ℝ) ^ 73) *
          ((63 / 64 : ℝ) * (2 : ℝ) ^ 480) :=
        mul_lt_mul_of_pos_left constantDiagonalBandReduction hcoef_pos
      _ = (16191 / 16384 : ℝ) * (2 : ℝ) ^ 553 := by
        calc
          ((257 / 256 : ℝ) * (2 : ℝ) ^ 73) *
              ((63 / 64 : ℝ) * (2 : ℝ) ^ 480) =
              ((257 / 256 : ℝ) * (63 / 64 : ℝ)) *
                ((2 : ℝ) ^ 73 * (2 : ℝ) ^ 480) := by ring
          _ = (16191 / 16384 : ℝ) * (2 : ℝ) ^ 553 := by
            rw [← pow_add]
            norm_num
  have hfirst : 2 * C_inductPositiveTermsReductionNonWhitneySkip n <
      (1 / 256 : ℝ) * (2 : ℝ) ^ 553 := by
    calc
      2 * C_inductPositiveTermsReductionNonWhitneySkip n <
          2 * ((8 / 9 : ℝ) * (2 : ℝ) ^ 542) :=
        mul_lt_mul_of_pos_left (constantNonWhitneySkipReduction hn) (by norm_num)
      _ = (16 / 9 : ℝ) * (2 : ℝ) ^ 542 := by ring
      _ < 8 * (2 : ℝ) ^ 542 := by
        apply mul_lt_mul_of_pos_right
        · norm_num
        · positivity
      _ = (1 / 256 : ℝ) * (2 : ℝ) ^ 553 := by
        calc
          8 * (2 : ℝ) ^ 542 = ((1 / 256 : ℝ) * (2 : ℝ) ^ 11) *
              (2 : ℝ) ^ 542 := by norm_num
          _ = (1 / 256 : ℝ) * ((2 : ℝ) ^ 11 * (2 : ℝ) ^ 542) := by ring
          _ = (1 / 256 : ℝ) * (2 : ℝ) ^ 553 := by
            rw [← pow_add]
  unfold C_inductPositiveTermsReductionWhitneyGap
  calc
    2 * C_inductPositiveTermsReductionNonWhitneySkip n +
        (2 : ℝ) ^ 19 * (C_uniPair ^ 2 + C_phiJProperties ^ 2) *
          C_diagonalBandReduction <
      (1 / 256 : ℝ) * (2 : ℝ) ^ 553 +
        (16191 / 16384 : ℝ) * (2 : ℝ) ^ 553 :=
      add_lt_add hfirst hsecond
    _ = (16255 / 16384 : ℝ) * (2 : ℝ) ^ 553 := by ring
    _ < (127 / 128 : ℝ) * (2 : ℝ) ^ 553 := by
      apply mul_lt_mul_of_pos_right
      · norm_num
      · positivity
end Auto
