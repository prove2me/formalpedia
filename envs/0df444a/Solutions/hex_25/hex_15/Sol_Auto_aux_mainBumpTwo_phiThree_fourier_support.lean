-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_phiThree_fourier_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:55.434212+00:00
-- url     : https://prove2.me/submissions/69fac546-5d31-4ae5-9932-3ecb724310f7

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_24.hex_a2.Thm_Auto_aux_mainBumpTwo_phiThree_fourier_support_small

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (k : ℤ) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 2) := by
  intro xi hxi
  have hmem := aux_mainBumpTwo_phiThree_fourier_support_small b k hxi
  unfold Auto.aux_annulusOne
  rcases hmem with hmem | hmem
  · constructor
    · rw [abs_of_nonpos (by linarith [hmem.2])]
      norm_num
      linarith [hmem.2]
    · rw [abs_of_nonpos (by linarith [hmem.2])]
      norm_num
      linarith [hmem.1]
  · constructor
    · rw [abs_of_nonneg (by linarith [hmem.1])]
      norm_num
      linarith [hmem.1]
    · rw [abs_of_nonneg (by linarith [hmem.1])]
      norm_num
      linarith [hmem.2]
end Auto
