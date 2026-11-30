-- Prove2me | solution 1 for Auto.aux_smoothing_phiZero_partial_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:39:58.932961+00:00
-- url     : https://prove2.me/submissions/f917d29e-c51d-4289-96a4-77402de48e31

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_8a.hex_49.Thm_Auto_aux_smoothing_G_mul_rescaled_theta_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (N : ℕ) :
    aux_integerIntervalSum (windowBasedBumpFunctions.phiZero b) (-2) (N : ℤ) =
      aux_realConvolution (aux_smoothing_G b)
        (fun x ↦ aux_smoothing_R b (-2) x - aux_smoothing_R b ((N : ℤ) + 1) x) := by
  have hsum : aux_integerIntervalSum
      (fun ell ↦ aux_realRescaled ((2 : ℝ) ^ ell)
        (windowBasedBumpFunctions.theta b)) (-2) (N : ℤ) =
      fun x ↦ aux_smoothing_R b (-2) x - aux_smoothing_R b ((N : ℤ) + 1) x := by
    have hraw := aux_bumpBasic_partial_sum_eq (fun y ↦ b.phi0 y) (-2 : ℤ) (N + 2)
    have hind : (-2 : ℤ) + ((N + 2 : ℕ) : ℤ) = (N : ℤ) := by omega
    rw [hind] at hraw
    rw [show windowBasedBumpFunctions.theta b = aux_thetaBasic (fun y ↦ b.phi0 y) by rfl]
    simpa [aux_smoothing_R] using hraw
  change aux_integerIntervalSum
    (fun ell ↦ aux_realConvolution (aux_smoothing_G b)
      (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b))) (-2) (N : ℤ) = _
  rw [show aux_integerIntervalSum
      (fun ell ↦ aux_realConvolution (aux_smoothing_G b)
        (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b))) (-2) (N : ℤ) =
      aux_realConvolution (aux_smoothing_G b) (aux_integerIntervalSum
        (fun ell ↦ aux_realRescaled ((2 : ℝ) ^ ell)
          (windowBasedBumpFunctions.theta b)) (-2) (N : ℤ)) by
        funext x
        unfold aux_integerIntervalSum aux_realConvolution
        change (∑ j ∈ Finset.Icc (-2 : ℤ) (N : ℤ),
          ∫ y : ℝ, aux_smoothing_G b y * aux_realRescaled ((2 : ℝ) ^ j)
            (windowBasedBumpFunctions.theta b) (x - y)) =
          ∫ y : ℝ, aux_smoothing_G b y * ∑ j ∈ Finset.Icc (-2 : ℤ) (N : ℤ),
            aux_realRescaled ((2 : ℝ) ^ j) (windowBasedBumpFunctions.theta b) (x - y)
        rw [show (fun y : ℝ => aux_smoothing_G b y * ∑ j ∈ Finset.Icc (-2 : ℤ) (N : ℤ),
            aux_realRescaled ((2 : ℝ) ^ j) (windowBasedBumpFunctions.theta b) (x - y)) =
            fun y : ℝ => ∑ j ∈ Finset.Icc (-2 : ℤ) (N : ℤ), aux_smoothing_G b y *
              aux_realRescaled ((2 : ℝ) ^ j) (windowBasedBumpFunctions.theta b) (x - y) by
              funext y
              rw [Finset.mul_sum]]
        rw [MeasureTheory.integral_finsetSum]
        intro ell _
        exact aux_smoothing_G_mul_rescaled_theta_integrable b ell x]
  rw [hsum]
end Auto
