-- Prove2me | solution 1 for Auto.aux_thetaTildeFourier_deriv_zero_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:05.598536+00:00
-- url     : https://prove2.me/submissions/62b39472-79de-4a55-8ba9-8a09a75c0a23

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_7e.hex_bd.Thm_Auto_aux_thetaPrimitive_tilde_fourier_support
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (m : ℕ) (xi : ℝ)
    (hxi : xi ∉ aux_frequencyAnnulus) :
    iteratedDeriv m (aux_thetaTildeFourier b) xi = 0 := by
  have hsupp : Function.support (aux_thetaTildeFourier b) ⊆
      aux_frequencyAnnulus := by
    simpa [aux_thetaTildeFourier] using aux_thetaPrimitive_tilde_fourier_support b
  have hclosed : IsClosed aux_frequencyAnnulus := by
    unfold aux_frequencyAnnulus
    exact isClosed_Icc.union isClosed_Icc
  have htsupp : tsupport (aux_thetaTildeFourier b) ⊆
      aux_frequencyAnnulus := closure_minimal hsupp hclosed
  have hderivSupp : Function.support
      (iteratedDeriv m (aux_thetaTildeFourier b)) ⊆ aux_frequencyAnnulus :=
    (subset_tsupport _).trans
      ((Auto.aux_tsupport_iteratedDeriv_subset
        (aux_thetaTildeFourier b) m).trans htsupp)
  apply Function.notMem_support.mp
  intro hmem
  exact hxi (hderivSupp hmem)
end Auto
