-- Prove2me | solution 1 for Auto.sumLMultiplierConvergenceL1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:11.762901+00:00
-- url     : https://prove2.me/submissions/f1aabcc3-c2aa-4cca-9ac8-a573492d3819

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_49.hex_8c.Thm_Auto_aux_lMultiplierPartialSum_boundary_tendsto_hMultiplier
public import Theorems.hex_9d.hex_9b.Thm_Auto_aux_lMultiplierPartialSum_eq_boundary
public import Theorems.hex_53.hex_3e.Thm_Auto_lMultiplier_memDoubleSequence

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) :
    MemDoubleSequence γ.k (lMultiplier γ ι) ∧
      ∀ i : Fin γ.k, ∀ j : ℤ,
        Tendsto (fun N : ℕ =>
          eLpNorm (lMultiplierPartialSum γ i j N - hMultiplier γ i j) 1 volume)
          atTop (nhds 0) := by
  refine ⟨lMultiplier_memDoubleSequence γ ι, ?_⟩
  intro i j
  have hendpoint := aux_lMultiplierPartialSum_boundary_tendsto_hMultiplier γ i j
  apply hendpoint.congr'
  filter_upwards [eventually_gt_atTop (geometricDelta γ)] with N hN
  rw [aux_lMultiplierPartialSum_eq_boundary γ i j N hN]
end Auto
