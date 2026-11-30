-- Prove2me | solution 1 for Auto.lMultiplierAtScale_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:00:13.197532+00:00
-- url     : https://prove2.me/submissions/2f922094-2d28-4135-9660-01cdd924a6f6

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_9a.hex_d8.Thm_Auto_lMultiplierAtScale_memDoubleSequence
public import Theorems.hex_ad.hex_e0.Thm_Auto_aux_lMultiplierAtScale_tendsto_integral_norm_atTop
public import Theorems.hex_b1.hex_83.Thm_Auto_aux_eLpNorm_one_le_of_integral_norm_le
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun t : ℝ => eLpNorm (lMultiplierAtScale γ t i j) 1 volume)
      atTop (nhds 0) := by
  have hraw := aux_lMultiplierAtScale_tendsto_integral_norm_atTop γ i j
  have hraw' : Tendsto (fun t : ℝ => ENNReal.ofReal
      (∫ v : RealPlane, |lMultiplierAtScale γ t i j v|)) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal hraw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (nhds 0)) hraw'
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hL : Integrable (lMultiplierAtScale γ t i j) :=
      Auto.aux_memW0_integrable_of_addHaar
        (lMultiplierAtScale_memDoubleSequence γ ht i j)
    refine aux_eLpNorm_one_le_of_integral_norm_le hL ?_
    simp only [Real.norm_eq_abs]
    exact le_rfl
end Auto
