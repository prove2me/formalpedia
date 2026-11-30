-- Prove2me | solution 1 for Auto.inductPositiveTermsReductionNonWhitney
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:01:35.022274+00:00
-- url     : https://prove2.me/submissions/eda84fe8-6fa8-4e0a-9e18-b8629f4fb023

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_a9.hex_84.Thm_Auto_CincreaseDataReduction_nonneg
public import Theorems.hex_5f.hex_71.Thm_Auto_vanishingDiagonalReduction
public import Theorems.hex_82.hex_21.Thm_Auto_oneScaleEstimateWindow
public import Theorems.hex_59.hex_a7.Thm_Auto_aux_nonWhitney_decompose
public import Theorems.hex_38.hex_8a.Thm_Auto_aux_nonWhitneyCorrection_fourier_cancel
public import Theorems.hex_72.hex_b8.Thm_Auto_aux_nonWhitneyData_frequencyDiagonalBound
public import Theorems.hex_84.hex_b8.Thm_Auto_aux_oneScaleWindowSequence_mem
public import Theorems.hex_8c.hex_41.Thm_Auto_aux_nonWhitneyCorrectionSequence_mem
public import Theorems.hex_16.hex_9b.Thm_Auto_aux_nonWhitneyCorrectionSequence_eq_const_mul_data
public import Theorems.hex_e3.hex_e2.Thm_Auto_aux_kernelSequenceSeminorm_const_mul
public import Theorems.hex_f4.hex_f5.Thm_Auto_kernelSequenceSeminorm_add_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (aux_nonWhitneySequence phi0 phi1 a) ≤
        ENNReal.ofReal C_inductPositiveTermsReductionNonWhitney := by
  have hCdiag : 0 ≤ C_diagonalBandReduction := by
    unfold C_diagonalBandReduction
    exact add_nonneg
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) CincreaseDataReduction_nonneg)
  let D := aux_nonWhitneyData a ha phi0 phi1 hpair
    (aux_nonWhitneyCorrection_fourier_cancel a ha phi0 phi1 hpair)
  have hDsupport : aux_frequencyDiagonalBound D := by
    dsimp [D]
    exact aux_nonWhitneyData_frequencyDiagonalBound a ha phi0 phi1 hpair _
  have hD := vanishingDiagonalReduction hn D hDsupport
  have hcorr_eq :
      (fun j => aux_liftPlaneKernel (aux_nonWhitneyCorrection phi0 phi1 a j)) =
        (fun j y => aux_nonWhitneyCorrectionConstant * aux_liftPlaneKernel (D.kernel j) y) := by
    dsimp [D]
    exact aux_nonWhitneyCorrectionSequence_eq_const_mul_data a ha phi0 phi1 hpair _
  have hcorr_bound :
      kernelSequenceSeminorm n 1 (by omega) (by omega)
          (fun j => aux_liftPlaneKernel (aux_nonWhitneyCorrection phi0 phi1 a j)) ≤
        ENNReal.ofReal (aux_nonWhitneyCorrectionConstant * C_diagonalBandReduction) := by
    rw [hcorr_eq, aux_kernelSequenceSeminorm_const_mul (by omega) (by omega)
      aux_nonWhitneyCorrectionConstant aux_nonWhitneyCorrectionConstant_pos.le]
    calc
      ENNReal.ofReal aux_nonWhitneyCorrectionConstant *
          kernelSequenceSeminorm n 1 (by omega) (by omega)
            (fun j => aux_liftPlaneKernel (D.kernel j)) ≤
          ENNReal.ofReal aux_nonWhitneyCorrectionConstant *
            ENNReal.ofReal C_diagonalBandReduction :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ = ENNReal.ofReal
          (aux_nonWhitneyCorrectionConstant * C_diagonalBandReduction) :=
        (ENNReal.ofReal_mul aux_nonWhitneyCorrectionConstant_pos.le).symm
  have hM0mem := aux_oneScaleWindowSequence_mem a ha phi0
  have hM1mem := aux_nonWhitneyCorrectionSequence_mem a ha phi0 phi1
  have hbase := oneScaleEstimateWindow hn a ha phi0 phi1 hpair
  have hOne : 0 ≤ C_oneScaleEstimateWindow := by
    norm_num [C_oneScaleEstimateWindow, C_uniPair]
  have hprod : 0 ≤ aux_nonWhitneyCorrectionConstant * C_diagonalBandReduction :=
    mul_nonneg aux_nonWhitneyCorrectionConstant_pos.le hCdiag
  rw [aux_nonWhitney_decompose phi0 phi1 a]
  calc
    kernelSequenceSeminorm n 1 (by omega) (by omega)
        (fun j => aux_oneScaleWindowSequence phi0 a j +
          aux_liftPlaneKernel (aux_nonWhitneyCorrection phi0 phi1 a j)) ≤
        kernelSequenceSeminorm n 1 (by omega) (by omega)
          (aux_oneScaleWindowSequence phi0 a) +
          kernelSequenceSeminorm n 1 (by omega) (by omega)
            (fun j => aux_liftPlaneKernel (aux_nonWhitneyCorrection phi0 phi1 a j)) :=
      kernelSequenceSeminorm_add_le (by omega) (by omega) _ _ hM0mem hM1mem
    _ ≤ ENNReal.ofReal C_oneScaleEstimateWindow +
        ENNReal.ofReal (aux_nonWhitneyCorrectionConstant * C_diagonalBandReduction) :=
      add_le_add hbase hcorr_bound
    _ = ENNReal.ofReal
        (C_oneScaleEstimateWindow +
          aux_nonWhitneyCorrectionConstant * C_diagonalBandReduction) :=
      (ENNReal.ofReal_add hOne hprod).symm
    _ = ENNReal.ofReal C_inductPositiveTermsReductionNonWhitney := by
      unfold aux_nonWhitneyCorrectionConstant
        C_inductPositiveTermsReductionNonWhitney
      ring
end Auto
