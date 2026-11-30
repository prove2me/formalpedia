-- Prove2me | solution 1 for Auto.aux_fourierPlane_nonWhitneyCorrection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:11:53.597606+00:00
-- url     : https://prove2.me/submissions/600a465e-9d49-4267-848d-2626b488861f

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_5a.hex_53.Thm_Auto_aux_fourierPlane_tensorSquare
public import Theorems.hex_4f.hex_c6.Thm_Auto_aux_fourierPlane_sub
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_77.hex_d2.Thm_Auto_aux_memW0_tensorSquare


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (f g h : ℝ → ℝ) (hf : MemW0 f) (hg : MemW0 g) (hh : MemW0 h)
    (xi eta : ℝ) :
    aux_fourierPlane (fun v => tensorSquare f v -
      (tensorSquare h v - tensorSquare g v)) (xi, eta) =
      aux_fourierReal f xi * aux_fourierReal f eta +
        aux_fourierReal g xi * aux_fourierReal g eta -
        aux_fourierReal h xi * aux_fourierReal h eta := by
  have hfT : MemW0 (tensorSquare f) := aux_memW0_tensorSquare f hf
  have hgT : MemW0 (tensorSquare g) := aux_memW0_tensorSquare g hg
  have hhT : MemW0 (tensorSquare h) := aux_memW0_tensorSquare h hh
  rw [aux_fourierPlane_sub _ _ (aux_memW0_integrable_of_addHaar hfT)
      (aux_memW0_integrable_of_addHaar (aux_memW0_sub hhT hgT)) (xi, eta),
    aux_fourierPlane_sub _ _ (aux_memW0_integrable_of_addHaar hhT)
      (aux_memW0_integrable_of_addHaar hgT) (xi, eta),
    aux_fourierPlane_tensorSquare, aux_fourierPlane_tensorSquare,
    aux_fourierPlane_tensorSquare]
  ring
end Auto
