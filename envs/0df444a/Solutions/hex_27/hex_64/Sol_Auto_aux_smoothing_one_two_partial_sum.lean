-- Prove2me | solution 1 for Auto.aux_smoothing_one_two_partial_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:37.474132+00:00
-- url     : https://prove2.me/submissions/db98f0dd-a5a2-47a7-85d5-1cdb33168ae1

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_51.hex_8b.Thm_Auto_aux_char_convolution_integer_sum_eq
public import Theorems.hex_6b.hex_71.Thm_Auto_aux_smoothing_convolution_Ico_eq_Icc
public import Theorems.hex_20.hex_9b.Thm_Auto_aux_smoothing_convolution_Ici_sub_eq_Ico
public import Theorems.hex_0d.hex_fb.Thm_Auto_aux_smoothing_rescaled_theta_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (N : ℕ) (hN : 1 ≤ N) :
    aux_integerIntervalSum
      (fun k ↦ fun y ↦ windowBasedBumpFunctions.phiOne b k y +
        windowBasedBumpFunctions.phiTwo b k y)
      (-(N : ℤ)) (-1) =
      aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (fun x ↦ aux_smoothing_R b (-(N : ℤ)) x - aux_smoothing_R b 0 x) := by
  have hterm (k : ℤ) :
      (fun y ↦ windowBasedBumpFunctions.phiOne b k y +
        windowBasedBumpFunctions.phiTwo b k y) =
      aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (aux_realRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.theta b)) := by
    unfold windowBasedBumpFunctions.phiOne windowBasedBumpFunctions.phiTwo
    exact aux_smoothing_convolution_Ici_sub_eq_Ico _
      (aux_smoothing_rescaled_theta_integrable b k)
  rw [show (fun k ↦ fun y ↦ windowBasedBumpFunctions.phiOne b k y +
      windowBasedBumpFunctions.phiTwo b k y) =
      fun k ↦ aux_realConvolution (aux_indicator (Set.Icc 0 1))
        (aux_realRescaled ((2 : ℝ) ^ k) (windowBasedBumpFunctions.theta b)) by
        funext k
        rw [hterm k, aux_smoothing_convolution_Ico_eq_Icc]]
  rw [aux_char_convolution_integer_sum_eq]
  have hsum := aux_bumpBasic_partial_sum_eq (fun y ↦ b.phi0 y)
    (-(N : ℤ)) (N - 1)
  have hind : (-(N : ℤ) + ((N - 1 : ℕ) : ℤ)) = -1 := by omega
  rw [hind] at hsum
  have hzeroScale : aux_realRescaled ((2 : ℝ) ^ ((-1 : ℤ) + 1))
      (fun y ↦ b.phi0 y) = fun y ↦ b.phi0 y := by
    funext y
    simp [aux_realRescaled]
  rw [show windowBasedBumpFunctions.theta b =
      aux_thetaBasic (fun y ↦ b.phi0 y) by rfl,
    hsum, hzeroScale]
  rw [aux_smoothing_convolution_Ico_eq_Icc]
  simp only [aux_smoothing_R]
  have hzero : aux_realRescaled ((2 : ℝ) ^ (0 : ℤ))
      (fun y ↦ b.phi0 y) = fun y ↦ b.phi0 y := by
    funext y
    simp [aux_realRescaled]
  rw [hzero]
end Auto
