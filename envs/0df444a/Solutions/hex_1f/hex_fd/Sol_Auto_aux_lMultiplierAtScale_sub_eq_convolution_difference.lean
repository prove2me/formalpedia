-- Prove2me | solution 1 for Auto.aux_lMultiplierAtScale_sub_eq_convolution_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:25.472836+00:00
-- url     : https://prove2.me/submissions/62e3ddff-3df3-42b8-93dd-fd746b2a08c0

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c4.hex_80.Thm_Auto_aux_integrable_lMultiplierAtScale_integrand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    lMultiplierAtScale γ s i j - lMultiplierAtScale γ t i j = fun v =>
      ∫ p : ℝ, hMultiplier γ i j (v.1 - p, v.2 - p) *
        (standardBumpRescale s p - standardBumpRescale t p) := by
  funext v
  rw [Pi.sub_apply, lMultiplierAtScale, lMultiplierAtScale]
  rw [← integral_sub
    (aux_integrable_lMultiplierAtScale_integrand γ i j v hs)
    (aux_integrable_lMultiplierAtScale_integrand γ i j v ht)]
  apply integral_congr_ae
  filter_upwards [] with p
  ring
end Auto
