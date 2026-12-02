-- Prove2me | solution 1 for UnitaryProducts.Separation.analyticAt_frameMult_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:08.857251+00:00
-- url     : https://prove2.me/submissions/61387915-e0a1-4de6-a6c5-2c0d984867c8

module
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Theorems.hex_0f.hex_ba.Thm_UnitaryProducts_Separation_analyticOnNhd_positiveFrameSeries
public import Theorems.hex_57.hex_1c.Thm_UnitaryProducts_Corrector_frameBound_abs_eq_frameMult
public import Theorems.hex_25.hex_bb.Thm_UnitaryProducts_Corrector_positiveFrameSeries_ofReal


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ContDiff FourierTransform Manifold
open Complex MeasureTheory Set Filter Function
noncomputable section
open UnitaryProducts UnitaryProducts.Separation
namespace UnitaryProducts.Separation
theorem _root_.solution : AnalyticAt ℝ UnitaryProducts.Corrector.frameMult 0 := by
  have hi : AnalyticAt ℝ (fun x : ℝ ↦ (x : ℂ)) 0 := Complex.ofRealCLM.analyticAt 0
  apply ((Complex.reCLM.analyticAt _).comp ((analyticOnNhd_positiveFrameSeries 0
    (by simp [Real.pi_pos])).restrictScalars.comp_of_eq hi (by simp))).congr
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
    (by simpa using Real.pi_pos : |(0 : ℝ)| < 2 * Real.pi)] with x hx
  change (UnitaryProducts.Corrector.positiveFrameSeries (x : ℂ)).re =
    UnitaryProducts.Corrector.frameMult x
  rw [UnitaryProducts.Corrector.positiveFrameSeries_ofReal, Complex.ofReal_re,
    UnitaryProducts.Corrector.frameBound_abs_eq_frameMult hx]
end UnitaryProducts.Separation
