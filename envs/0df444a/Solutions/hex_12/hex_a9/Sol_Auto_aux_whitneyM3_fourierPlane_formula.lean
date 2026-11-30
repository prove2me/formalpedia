-- Prove2me | solution 1 for Auto.aux_whitneyM3_fourierPlane_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:15:39.372888+00:00
-- url     : https://prove2.me/submissions/45bde5cd-4df3-42c2-bb23-da9793c8e85f

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_4f.hex_c6.Thm_Auto_aux_fourierPlane_sub
public import Theorems.hex_69.hex_5d.Thm_Auto_aux_fourierPlane_tensor
public import Theorems.hex_06.hex_0d.Thm_Auto_aux_memW0_const_mul_nonneg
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
    (K : RealPlane → ℝ) (p f : ℝ → ℝ)
    (hK : MemW0 K) (hp : MemW0 p) (hf : MemW0 f)
    (xi eta : ℝ) :
    aux_fourierPlane
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) (xi, eta) =
      aux_fourierPlane K (xi, eta) -
        (2 * (aux_fourierReal f xi * aux_fourierReal f eta) -
          aux_fourierReal p xi * aux_fourierReal p eta) := by
  have hpT : MemW0 (tensorSquare p) := aux_memW0_tensorSquare p hp
  have hfT : MemW0 (tensorSquare f) := aux_memW0_tensorSquare f hf
  have h2fT : MemW0 (fun v => 2 * tensorSquare f v) :=
    aux_memW0_const_mul_nonneg hfT 2 (by norm_num)
  have hfp : aux_fourierPlane (tensorSquare f) (xi, eta) =
      aux_fourierReal f xi * aux_fourierReal f eta := by
    change aux_fourierPlane (fun v : RealPlane => f v.1 * f v.2) (xi, eta) = _
    exact aux_fourierPlane_tensor f f xi eta
  have hpp : aux_fourierPlane (tensorSquare p) (xi, eta) =
      aux_fourierReal p xi * aux_fourierReal p eta := by
    change aux_fourierPlane (fun v : RealPlane => p v.1 * p v.2) (xi, eta) = _
    exact aux_fourierPlane_tensor p p xi eta
  rw [aux_fourierPlane_sub _ _ (aux_memW0_integrable_of_addHaar hK)
      (aux_memW0_integrable_of_addHaar (aux_memW0_sub h2fT hpT)) (xi, eta),
    aux_fourierPlane_sub _ _ (aux_memW0_integrable_of_addHaar h2fT)
      (aux_memW0_integrable_of_addHaar hpT) (xi, eta),
    aux_fourierPlane_const_mul, hfp, hpp]
  norm_num
end Auto
