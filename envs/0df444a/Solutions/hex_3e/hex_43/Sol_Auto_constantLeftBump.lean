-- Prove2me | solution 1 for Auto.constantLeftBump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:56.923944+00:00
-- url     : https://prove2.me/submissions/4331837e-0fe8-410b-bbba-621150a030ba

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_33.hex_5d.Thm_Auto_aux_mainBumpTwo_C_mainAuxTwo_sharp

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_leftBump n < (33 / 64 : ℝ) * (2 : ℝ) ^ 636 := by
  have haux := aux_mainBumpTwo_C_mainAuxTwo_sharp hn
  have hcpos : 0 < ((2 : ℝ) ^ 14 * C_uniPair) ^ 2 := by
    norm_num [C_uniPair]
  have hcsq : ((2 : ℝ) ^ 14 * C_uniPair) ^ 2 = (2 : ℝ) ^ 58 := by
    rw [C_uniPair, ← pow_add, ← pow_mul]
  unfold C_leftBump
  calc
    C_mainAuxTwo n * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2 <
        ((4191 / 8192 : ℝ) * (2 : ℝ) ^ 578) *
          ((2 : ℝ) ^ 14 * C_uniPair) ^ 2 :=
      mul_lt_mul_of_pos_right haux hcpos
    _ = (4191 / 8192 : ℝ) * (2 : ℝ) ^ 636 := by
      rw [hcsq]
      calc
        ((4191 / 8192 : ℝ) * (2 : ℝ) ^ 578) * (2 : ℝ) ^ 58 =
            (4191 / 8192 : ℝ) * ((2 : ℝ) ^ 578 * (2 : ℝ) ^ 58) := by
              set_option exponentiation.threshold 1000 in
                ring
        _ = (4191 / 8192 : ℝ) * (2 : ℝ) ^ (578 + 58) := by
              rw [← pow_add]
        _ = (4191 / 8192 : ℝ) * (2 : ℝ) ^ 636 := by norm_num
    _ < (33 / 64 : ℝ) * (2 : ℝ) ^ 636 := by
      apply mul_lt_mul_of_pos_right
      · norm_num
      · positivity
end Auto
