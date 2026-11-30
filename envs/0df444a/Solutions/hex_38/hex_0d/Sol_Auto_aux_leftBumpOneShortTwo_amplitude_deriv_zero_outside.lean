-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_amplitude_deriv_zero_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:43:06.679127+00:00
-- url     : https://prove2.me/submissions/dff6fe45-c499-4bff-a7be-160fa5558a17

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_07.hex_9b.Thm_Auto_aux_leftBumpOneShortTwo_amplitude_support
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (k : ℤ) (m : ℕ) (xi : ℝ) (hxi : xi ∉ aux_frequencyAnnulus) :
    iteratedDeriv m (aux_leftBumpOneShortTwo_amplitude b k) xi = 0 := by
  have hclosed : IsClosed aux_frequencyAnnulus := by
    unfold aux_frequencyAnnulus
    exact isClosed_Icc.union isClosed_Icc
  have htsupp : tsupport (aux_leftBumpOneShortTwo_amplitude b k) ⊆ aux_frequencyAnnulus :=
    closure_minimal (aux_leftBumpOneShortTwo_amplitude_support b k) hclosed
  have hderivSupp : Function.support (iteratedDeriv m (aux_leftBumpOneShortTwo_amplitude b k)) ⊆
      aux_frequencyAnnulus :=
    (subset_tsupport _).trans
      ((aux_tsupport_iteratedDeriv_subset (aux_leftBumpOneShortTwo_amplitude b k) m).trans htsupp)
  apply Function.notMem_support.mp
  intro hmem
  exact hxi (hderivSupp hmem)
end Auto
