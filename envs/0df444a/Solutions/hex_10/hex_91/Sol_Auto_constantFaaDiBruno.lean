-- Prove2me | solution 1 for Auto.constantFaaDiBruno
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:33:11.895423+00:00
-- url     : https://prove2.me/submissions/57511009-429d-4baa-9ea8-22950693a2e7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4f.hex_4b.Thm_Auto_aux_C_faaDiBruno_zero_le
public import Theorems.hex_53.hex_13.Thm_Auto_aux_C_faaDiBruno_bound
public import Theorems.hex_40.hex_12.Thm_Auto_aux_C_faaDiBruno_one_lt
public import Theorems.hex_f5.hex_36.Thm_Auto_aux_C_faaDiBruno_two_lt
public import Theorems.hex_91.hex_f4.Thm_Auto_aux_C_faaDiBruno_three_lt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    C_faaDiBruno N ≤ (2 : ℝ) ^ (10 * (N + 1) ^ 3) ∧
      C_faaDiBruno 0 ≤ 72 ∧ C_faaDiBruno 1 < (2 : ℝ) ^ 15 ∧
        C_faaDiBruno 2 < (2 : ℝ) ^ 34 ∧ C_faaDiBruno 3 < (2 : ℝ) ^ 58 := by
  refine ⟨aux_C_faaDiBruno_bound N, aux_C_faaDiBruno_zero_le, ?_, ?_, ?_⟩
  · calc
      C_faaDiBruno 1 < 27648 := aux_C_faaDiBruno_one_lt
      _ < (2 : ℝ) ^ 15 := by norm_num
  · calc
      C_faaDiBruno 2 < 8852889600 := aux_C_faaDiBruno_two_lt
      _ < (2 : ℝ) ^ 34 := by norm_num
  · calc
      C_faaDiBruno 3 < 255689986286813184 := aux_C_faaDiBruno_three_lt
      _ < (2 : ℝ) ^ 58 := by norm_num
end Auto
