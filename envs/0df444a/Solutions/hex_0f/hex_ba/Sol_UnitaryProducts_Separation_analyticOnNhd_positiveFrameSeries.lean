-- Prove2me | solution 1 for UnitaryProducts.Separation.analyticOnNhd_positiveFrameSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:49.502136+00:00
-- url     : https://prove2.me/submissions/dae1a126-c735-44bb-af98-9113c421f241

module
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Theorems.hex_e7.hex_ae.Thm_UnitaryProducts_Corrector_analyticOnNhd_tsum_coeff
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg
public import Theorems.hex_82.hex_cf.Thm_UnitaryProducts_Corrector_summable_frameBound_majorant


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ContDiff FourierTransform Manifold
open Complex MeasureTheory Set Filter Function
noncomputable section
open UnitaryProducts UnitaryProducts.Separation
namespace UnitaryProducts.Separation
theorem _root_.solution : AnalyticOnNhd ℂ
    (UnitaryProducts.Corrector.positiveFrameSeries : ℂ → ℂ) (Metric.ball 0 (2 * Real.pi)) := by
  refine UnitaryProducts.Corrector.analyticOnNhd_tsum_coeff (by positivity) fun r hr0 hr ↦ ?_
  simpa only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (UnitaryProducts.Corrector.frameCoeff_nonneg _)] using
    UnitaryProducts.Corrector.summable_frameBound_majorant hr0 hr
end UnitaryProducts.Separation
