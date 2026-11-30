-- Prove2me | solution 1 for Auto.aux_phiJ_p_zero_of_not_ann3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:29:16.25202+00:00
-- url     : https://prove2.me/submissions/f8717022-f934-4232-801a-ead0c6a5a745

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_1f.hex_0b.Thm_Auto_aux_phiJ_P_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 2) => (Psi x : ℂ))) ⊆
        Auto.aux_productSet
          (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)))
    (xi : ℝ) (hx : xi ∉ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)) :
    aux_phiJ_p Psi xi = 0 := by
  have hzero : aux_phiJ_P Psi xi = 0 := by
    apply Function.notMem_support.mp
    intro h
    exact hx (aux_phiJ_P_support Psi hsupp h)
  exact congrArg Complex.re hzero
end Auto
