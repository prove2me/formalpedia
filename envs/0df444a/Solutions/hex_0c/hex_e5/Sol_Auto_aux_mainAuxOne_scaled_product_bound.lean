-- Prove2me | solution 1 for Auto.aux_mainAuxOne_scaled_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:07:55.750468+00:00
-- url     : https://prove2.me/submissions/a46712c6-722a-4cdd-a8bc-b4d292208ef5

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_57.hex_87.Thm_Auto_aux_mainAuxOne_scaledWindowSchwartz_support
public import Theorems.hex_5c.hex_4c.Thm_Auto_aux_mainAuxOne_scaledWindowSchwartz_deriv
public import Theorems.hex_2f.hex_68.Thm_Auto_inductPositiveTermsReductionWhitneyProduct


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (psi : SchwartzMap ℝ ℝ) (hpsi : aux_mainAuxiliaryHypotheses psi)
    (t : ℝ) (ht : t ∈ Set.Icc 1 2) (a : ℤ → ℝ) (ha : SpacedSequence a) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_whitneyProductSequence
        (aux_mainAuxOne_scaledWindowSchwartz psi t
          (lt_of_lt_of_le zero_lt_one ht.1)) a) ≤
      ENNReal.ofReal (C_inductPositiveTermsReductionWhitneyProduct n) := by
  apply inductPositiveTermsReductionWhitneyProduct hn a ha
  · exact aux_mainAuxOne_scaledWindowSchwartz_support psi hpsi t ht
  · exact aux_mainAuxOne_scaledWindowSchwartz_deriv psi hpsi t ht
end Auto
