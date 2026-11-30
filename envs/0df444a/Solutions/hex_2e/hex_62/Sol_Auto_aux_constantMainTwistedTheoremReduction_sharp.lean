-- Prove2me | solution 1 for Auto.aux_constantMainTwistedTheoremReduction_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:54:49.86513+00:00
-- url     : https://prove2.me/submissions/f78fffcf-82f4-4733-b97b-c372115b0ab1

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_d6.hex_e6.Thm_Auto_constantMainBumpOne
public import Theorems.hex_ca.hex_43.Thm_Auto_constantMainBumpTwo
public import Theorems.hex_3e.hex_43.Thm_Auto_constantLeftBump
public import Theorems.hex_f0.hex_fa.Thm_Auto_constantLeftBumpOne

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    C_mainTwistedTheorem n < (7 / 8 : ℝ) * (2 : ℝ) ^ 666 := by
  have h1 := constantMainBumpOne hn
  have h2 := constantMainBumpTwo hn
  have h3 := constantLeftBump hn
  have h4 := constantLeftBumpOne hn
  have h2' : (2 : ℝ) ^ 6 * C_mainBumpTwo n <
      (2 : ℝ) ^ 6 * ((27 / 32 : ℝ) * (2 : ℝ) ^ 658) :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  have h4' : (2 : ℝ) ^ 6 * C_leftBumpOne n <
      (2 : ℝ) ^ 6 * ((23 / 32 : ℝ) * (2 : ℝ) ^ 636) :=
    mul_lt_mul_of_pos_left h4 (by positivity)
  have hinter :
      C_mainBumpOne n + (2 : ℝ) ^ 6 * C_mainBumpTwo n + C_leftBump n +
          (2 : ℝ) ^ 6 * C_leftBumpOne n <
        (7 / 8 : ℝ) * (2 : ℝ) ^ 610 +
          (2 : ℝ) ^ 6 * ((27 / 32 : ℝ) * (2 : ℝ) ^ 658) +
          (33 / 64 : ℝ) * (2 : ℝ) ^ 636 +
          (2 : ℝ) ^ 6 * ((23 / 32 : ℝ) * (2 : ℝ) ^ 636) := by
    exact add_lt_add (add_lt_add (add_lt_add h1 h2') h3) h4'
  unfold C_mainTwistedTheorem
  calc
    (2 : ℝ) ^ 2 *
        (C_mainBumpOne n + (2 : ℝ) ^ 6 * C_mainBumpTwo n + C_leftBump n +
          (2 : ℝ) ^ 6 * C_leftBumpOne n) <
        (2 : ℝ) ^ 2 *
          ((7 / 8 : ℝ) * (2 : ℝ) ^ 610 +
            (2 : ℝ) ^ 6 * ((27 / 32 : ℝ) * (2 : ℝ) ^ 658) +
            (33 / 64 : ℝ) * (2 : ℝ) ^ 636 +
            (2 : ℝ) ^ 6 * ((23 / 32 : ℝ) * (2 : ℝ) ^ 636)) :=
      mul_lt_mul_of_pos_left hinter (by positivity)
    _ < (7 / 8 : ℝ) * (2 : ℝ) ^ 666 := by
      set_option exponentiation.threshold 1000 in
        norm_num
end Auto
