-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_amplitude_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:09.940479+00:00
-- url     : https://prove2.me/submissions/44e59761-8ee8-48c1-8bcc-a72b9abadbd0

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_6a.hex_5b.Thm_Auto_aux_leftBumpOneShortTwo_fourier_deriv_zero_outside

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ) :
    Function.support (aux_leftBumpOneShortTwo_amplitude b k) ⊆ aux_frequencyAnnulus := by
  intro xi hxi
  by_contra hout
  have h0 := aux_leftBumpOneShortTwo_fourier_deriv_zero_outside b 0 xi hout
  have h1 := aux_leftBumpOneShortTwo_fourier_deriv_zero_outside b 1 xi hout
  apply Function.mem_support.mp hxi
  simp only [iteratedDeriv_zero] at h0
  simp [aux_leftBumpOneShortTwo_amplitude, h0, h1]
end Auto
