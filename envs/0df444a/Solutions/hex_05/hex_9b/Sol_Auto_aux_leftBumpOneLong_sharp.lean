-- Prove2me | solution 1 for Auto.aux_leftBumpOneLong_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:30.626052+00:00
-- url     : https://prove2.me/submissions/a70fa20d-905f-4cd1-9214-265db6ee7e25

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_0c.hex_a1.Thm_Auto_aux_leftBumpOneLong_whitney_sharp
public import Theorems.hex_a8.hex_1c.Thm_Auto_constantThetaPrimitive


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_leftBumpOneLong n <
      (1397 / 2048 : ℝ) * (2 : ℝ) ^ 625 := by
  have hW := aux_leftBumpOneLong_whitney_sharp hn
  have hP := (constantThetaPrimitive 2 (by norm_num) (by norm_num [N_uniPair])).2
  have hPnonneg : 0 ≤ C_thetaPrimitive 2 := by
    norm_num [C_thetaPrimitive, C_uniPair]
  have hPpos : 0 < C_thetaPrimitive 2 := by
    norm_num [C_thetaPrimitive, C_uniPair]
  unfold C_leftBumpOneLong
  calc
    (2 : ℝ) ^ 6 * C_inductPositiveTermsReductionWhitney n * C_thetaPrimitive 2 ^ 2 <
      (2 : ℝ) ^ 6 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) * C_thetaPrimitive 2 ^ 2 := by
        gcongr
    _ ≤ (2 : ℝ) ^ 6 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) * ((2 : ℝ) ^ 31) ^ 2 := by
        gcongr
    _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 625 := by
      rw [show ((2 : ℝ) ^ 31) ^ 2 = (2 : ℝ) ^ 62 by rw [← pow_mul]]
      calc
        (2 : ℝ) ^ 6 * ((1397 / 2048 : ℝ) * (2 : ℝ) ^ 557) *
            (2 : ℝ) ^ 62 =
            (1397 / 2048 : ℝ) * ((2 : ℝ) ^ 6 * (2 : ℝ) ^ 557 * (2 : ℝ) ^ 62) := by
              set_option exponentiation.threshold 1000 in
                ring
        _ = (1397 / 2048 : ℝ) * (2 : ℝ) ^ 625 := by
          rw [← pow_add, ← pow_add]
end Auto
