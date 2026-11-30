-- Prove2me | solution 1 for Auto.aux_smoothing_scaled_convolution_tendsto_L2_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:50:37.153716+00:00
-- url     : https://prove2.me/submissions/39111513-e205-47b8-a562-0bdbac89e3ad

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_d4.hex_e3.Thm_Auto_aux_smoothing_scaled_convolution_tendsto_L2

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f psi : ℝ → ℝ)
    (hf : Integrable f) (hpsi : Integrable psi) (hpsim : Measurable psi)
    (C : ℝ) (hC : ∀ y, |psi y| ≤ C) :
    Tendsto (fun N : ℕ => eLpNorm
      (aux_realConvolution f (aux_realRescaled ((2 : ℝ) ^ ((N + 1 : ℕ) : ℤ)) psi))
      2 volume) atTop (nhds 0) := by
  have hbase := aux_smoothing_scaled_convolution_tendsto_L2 f psi hf hpsi hpsim C hC
  have hshift := hbase.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def] using hshift
end Auto
