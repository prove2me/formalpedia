-- Prove2me | solution 1 for Auto.aux_smoothing_Ico_approximate_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:00.115134+00:00
-- url     : https://prove2.me/submissions/f676f877-bca5-4904-8e18-f09e5b685000

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_a0.hex_4f.Thm_Auto_aux_char_translation_integral_norm_tendsto
public import Theorems.hex_61.hex_e4.Thm_Auto_aux_raw_approximate_identity_L2
public import Theorems.hex_e4.hex_39.Thm_Auto_aux_zpow_neg_nat_tendsto_zero_within
public import Theorems.hex_5e.hex_92.Thm_Auto_aux_phi0_integral_one
public import Theorems.hex_d6.hex_5f.Thm_Auto_aux_smoothing_indicator_Ico_ae_eq_Icc
public import Theorems.hex_1b.hex_72.Thm_Auto_aux_smoothing_indicator_Ico_data

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Tendsto (fun N : ℕ => eLpNorm (fun x : ℝ =>
      aux_realConvolution (aux_indicator (Set.Ico 0 1))
        (aux_smoothing_R b (-(N : ℤ))) x - aux_indicator (Set.Icc 0 1) x) 2 volume)
      atTop (nhds 0) := by
  rcases aux_smoothing_indicator_Ico_data with ⟨hI, hImeas, hIbound⟩
  have hphi : Integrable (fun x : ℝ ↦ b.phi0 x) := b.phi0.integrable
  have hphiMeas : Measurable (fun x : ℝ ↦ b.phi0 x) := b.phi0.continuous.measurable
  have hmass : ∫ x : ℝ, b.phi0 x = 1 := aux_phi0_integral_one b
  have htrans := aux_char_translation_integral_norm_tendsto hI
  have happrox := aux_raw_approximate_identity_L2
    (aux_indicator (Set.Ico 0 1)) (fun x : ℝ ↦ b.phi0 x)
    hI hImeas hphi hphiMeas 1 hIbound hmass htrans
  have hscaled := happrox.comp aux_zpow_neg_nat_tendsto_zero_within
  apply Tendsto.congr' ?_ hscaled
  filter_upwards [] with N
  apply eLpNorm_congr_ae
  filter_upwards [aux_smoothing_indicator_Ico_ae_eq_Icc] with x hx
  simp only [aux_smoothing_R]
  rw [hx]
end Auto
