-- Prove2me | Definitions.hex_c7.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_SG32Bridge
-- name    : SingularityLab_C2ProofContext_Geometry_SG32Bridge
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:41:07.94431+00:00
-- url     : https://prove2.me/theorems/c7ec0aa4-01cc-597b-87f3-1445b4c78887
-- title:
--   Singularity Theorems II: SG32Bridge construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG32Bridge`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG32Spec.chiForm_eq`, `SingularityLab.Geometry.SG32Spec.diff_ell`, `SingularityLab.Geometry.SG32Spec.diff_fderiv_surfRead`, `SingularityLab.Geometry.SG32Spec.diff_surfRead`, `SingularityLab.Geometry.SG32Spec.eventually_line`, `SingularityLab.Geometry.SG32Spec.fderiv_fderiv_apply`, `SingularityLab.Geometry.SG32Spec.gBase_ell_ell`, `SingularityLab.Geometry.SG32Spec.gBase_ell_tan`, `SingularityLab.Geometry.SG32Spec.gBase_eq`, `SingularityLab.Geometry.SG32Spec.hasDerivAt_g_line`, `SingularityLab.Geometry.SG32Spec.surfRead_self`, `SingularityLab.Geometry.SG32Spec.surfTan_injective`, `SingularityLab.Geometry.SG32Spec.weingarten_secondFF`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG32Bridge.lean, retained whole commands within lines 48–207. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG32Bridge.lean#L48-L207. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_f9.hex_0f.Def_SingularityLab_C2ProofContext_Geometry_C2ConjIndex
import Definitions.hex_52.hex_d0.Def_SingularityLab_C2ProofContext_Geometry_SG32Spec

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.C1Along
end SingularityLab.Geometry.C1Along
namespace SingularityLab.Geometry.FormAlg
end SingularityLab.Geometry.FormAlg
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.PW
end SingularityLab.Geometry.PW
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.PlaneWave
end SingularityLab.Geometry.PlaneWave
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG25Spec
end SingularityLab.Geometry.SG25Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
namespace SingularityLab.Geometry.SG29RSpec
end SingularityLab.Geometry.SG29RSpec
namespace SingularityLab.Geometry.SG29Spec
end SingularityLab.Geometry.SG29Spec
namespace SingularityLab.Geometry.SG30Spec
end SingularityLab.Geometry.SG30Spec
namespace SingularityLab.Geometry.SG31Spec
end SingularityLab.Geometry.SG31Spec
namespace SingularityLab.Geometry.SG32Spec
end SingularityLab.Geometry.SG32Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.ForwardHalfPlateauAverage
end SingularityLab.MatrixODE.ForwardHalfPlateauAverage
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
namespace SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
end SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.IsVariation
end SingularityLab.Geometry.LorentzMetric.IsVariation
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch
namespace SingularityLab.Geometry.LorentzMetric.UNData
end SingularityLab.Geometry.LorentzMetric.UNData
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
end SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate
namespace SingularityLab.Geometry.LorentzSpacetime.C1At
end SingularityLab.Geometry.LorentzSpacetime.C1At
namespace SingularityLab.Geometry.LorentzSpacetime.CCone
end SingularityLab.Geometry.LorentzSpacetime.CCone
namespace SingularityLab.Geometry.LorentzSpacetime.CLIn
end SingularityLab.Geometry.LorentzSpacetime.CLIn
namespace SingularityLab.Geometry.LorentzSpacetime.Caus
end SingularityLab.Geometry.LorentzSpacetime.Caus
namespace SingularityLab.Geometry.LorentzSpacetime.CausLen
end SingularityLab.Geometry.LorentzSpacetime.CausLen
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover
end SingularityLab.Geometry.LorentzSpacetime.CausalCover
namespace SingularityLab.Geometry.LorentzSpacetime.Chain
end SingularityLab.Geometry.LorentzSpacetime.Chain
namespace SingularityLab.Geometry.LorentzSpacetime.ChartC
end SingularityLab.Geometry.LorentzSpacetime.ChartC
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.ChartT
end SingularityLab.Geometry.LorentzSpacetime.ChartT
namespace SingularityLab.Geometry.LorentzSpacetime.Chron
end SingularityLab.Geometry.LorentzSpacetime.Chron
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg
end SingularityLab.Geometry.LorentzSpacetime.GSeg
namespace SingularityLab.Geometry.LorentzSpacetime.HyperData
end SingularityLab.Geometry.LorentzSpacetime.HyperData
namespace SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
end SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzSpacetime.IsAchronal
end SingularityLab.Geometry.LorentzSpacetime.IsAchronal
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
end SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
end SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal
namespace SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
end SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike
namespace SingularityLab.Geometry.LorentzSpacetime.IsPiece
end SingularityLab.Geometry.LorentzSpacetime.IsPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart
end SingularityLab.Geometry.LorentzSpacetime.LCChart
namespace SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
end SingularityLab.Geometry.LorentzSpacetime.NoPastEnd
namespace SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.PW
end SingularityLab.Geometry.LorentzSpacetime.PW
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.PastRay
end SingularityLab.Geometry.LorentzSpacetime.PastRay
namespace SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.RicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.ScreenData
end SingularityLab.Geometry.LorentzSpacetime.ScreenData
namespace SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
end SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt
namespace SingularityLab.Geometry.LorentzSpacetime.TCone
end SingularityLab.Geometry.LorentzSpacetime.TCone
namespace SingularityLab.Geometry.LorentzSpacetime.TL
end SingularityLab.Geometry.LorentzSpacetime.TL
namespace SingularityLab.Geometry.LorentzSpacetime.TLs
end SingularityLab.Geometry.LorentzSpacetime.TLs
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
end SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage
namespace SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
end SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
end SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk
namespace SingularityLab.Geometry.LorentzMetric.UNData.mk
end SingularityLab.Geometry.LorentzMetric.UNData.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
end SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk
namespace SingularityLab.Geometry.LorentzSpacetime.Chain.mk
end SingularityLab.Geometry.LorentzSpacetime.Chain.mk
namespace SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
end SingularityLab.Geometry.LorentzSpacetime.GSeg.mk
namespace SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
end SingularityLab.Geometry.LorentzSpacetime.LCChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}



theorem surfRead_self : surfRead (E := E) σ u₀ u₀ = chartAt E (σ u₀) (σ u₀) := rfl

theorem gBase_eq : gBase S σ u₀ = (S.met (σ u₀)).g (surfRead (E := E) σ u₀ u₀) := rfl



theorem eventually_line {P : (Fin d → ℝ) → Prop} (h : ∀ᶠ u in 𝓝 u₀, P u) (v : Fin d → ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), P (u₀ + s • v) := by
  have hc : Tendsto (fun s : ℝ => u₀ + s • v) (𝓝 0) (𝓝 u₀) :=
    ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun s : ℝ => u₀ + s • v)).tendsto' 0 u₀ (by simp)
  exact hc.eventually h

theorem diff_surfRead (h : IsNullNormalSurfaceAt S σ ℓ u₀) :
    DifferentiableAt ℝ (surfRead (E := E) σ u₀) u₀ :=
  h.2.1.differentiableAt (by norm_num)

theorem diff_ell (h : IsNullNormalSurfaceAt S σ ℓ u₀) : DifferentiableAt ℝ ℓ u₀ :=
  h.2.2.1.differentiableAt (by norm_num)

theorem diff_fderiv_surfRead (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v : Fin d → ℝ) :
    DifferentiableAt ℝ (fun u => fderiv ℝ (surfRead (E := E) σ u₀) u v) u₀ :=
  ((h.2.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const v)

theorem fderiv_fderiv_apply (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v w : Fin d → ℝ) :
    fderiv ℝ (fun u => fderiv ℝ (surfRead (E := E) σ u₀) u v) u₀ w =
      fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) u₀ w v := by
  have hd := (h.2.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v u₀)).fderiv]
  simp

/-- Derivative of `s ↦ g(c σ(u₀ + s v))(X, Y)` along a surface line (metric compatibility). -/
theorem hasDerivAt_g_line (h : IsNullNormalSurfaceAt S σ ℓ u₀) {Xf Yf : (Fin d → ℝ) → E}
    (hX : DifferentiableAt ℝ Xf u₀) (hY : DifferentiableAt ℝ Yf u₀) (v : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => (S.met (σ u₀)).g (surfRead σ u₀ (u₀ + s • v))
        (Xf (u₀ + s • v)) (Yf (u₀ + s • v)))
      (gBase S σ u₀ ((S.met (σ u₀)).Γ (chartAt E (σ u₀) (σ u₀)) (surfTan σ u₀ v) (Xf u₀))
          (Yf u₀) +
        gBase S σ u₀ (Xf u₀)
          ((S.met (σ u₀)).Γ (chartAt E (σ u₀) (σ u₀)) (surfTan σ u₀ v) (Yf u₀)) +
        gBase S σ u₀ (fderiv ℝ Xf u₀ v) (Yf u₀) + gBase S σ u₀ (Xf u₀) (fderiv ℝ Yf u₀ v)) 0 := by
  have hU : surfRead (E := E) σ u₀ u₀ ∈ (S.met (σ u₀)).U := S.met_mem_U (σ u₀)
  have hφd := diff_surfRead S h
  have hgφ : DifferentiableAt ℝ (fun z => (S.met (σ u₀)).g (surfRead σ u₀ z)) u₀ :=
    ((S.met (σ u₀)).differentiableAt_g hU).comp u₀ hφd
  have hh := ((hasDerivAt_line hgφ v).clm_apply (hasDerivAt_line hX v)).clm_apply
    (hasDerivAt_line hY v)
  refine hh.congr_deriv ?_
  have hc : fderiv ℝ (fun z => (S.met (σ u₀)).g (surfRead σ u₀ z)) u₀ v =
      fderiv ℝ (S.met (σ u₀)).g (surfRead σ u₀ u₀) (fderiv ℝ (surfRead σ u₀) u₀ v) := by
    have hcomp : HasFDerivAt (fun z => (S.met (σ u₀)).g (surfRead σ u₀ z))
        ((fderiv ℝ (S.met (σ u₀)).g (surfRead σ u₀ u₀)).comp (fderiv ℝ (surfRead σ u₀) u₀)) u₀ :=
      ((S.met (σ u₀)).differentiableAt_g hU).hasFDerivAt.comp u₀ hφd.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  simp only [zero_smul, add_zero, _root_.add_apply, hc, (S.met (σ u₀)).compat hU]
  simp only [gBase, surfTan, surfRead_self]





/-- Weingarten relation `g(∇_wℓ, ∂_vσ) = −II_ℓ(w,v)`. -/
theorem weingarten_secondFF (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v w : Fin d → ℝ) :
    gBase S σ u₀ (nullWeingarten S σ ℓ u₀ w) (surfTan σ u₀ v) = -nullSecondFF S σ ℓ u₀ w v := by
  have hl := diff_ell S h
  have hφ' := diff_fderiv_surfRead S h v
  have hd := hasDerivAt_g_line S h hl hφ' w
  have hzero : (fun s : ℝ => (S.met (σ u₀)).g (surfRead σ u₀ (u₀ + s • w))
      (ℓ (u₀ + s • w)) (fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) v)) =ᶠ[𝓝 0]
      fun _ => 0 :=
    (eventually_line h.2.2.2.2.1 w).mono fun s hs => hs.2 v
  have h0 := (hd.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [fderiv_fderiv_apply S h v w] at h0
  simp only [nullWeingarten, nullSecondFF, map_add, _root_.add_apply, gBase_eq, surfTan,
    surfRead_self] at h0 ⊢
  linarith



theorem chiForm_eq (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v w : Fin d → ℝ) :
    chiForm S σ ℓ u₀ v w = -nullSecondFF S σ ℓ u₀ w v := by
  rw [chiForm, gBase, (S.met (σ u₀)).symm (S.met_mem_U (σ u₀)), ← gBase,
    weingarten_secondFF S h]















theorem gBase_ell_ell (h : IsNullNormalSurfaceAt S σ ℓ u₀) : gBase S σ u₀ (ℓ u₀) (ℓ u₀) = 0 :=
  h.2.2.2.2.1.self_of_nhds.1

theorem gBase_ell_tan (h : IsNullNormalSurfaceAt S σ ℓ u₀) (w : Fin d → ℝ) :
    gBase S σ u₀ (ℓ u₀) (surfTan σ u₀ w) = 0 :=
  h.2.2.2.2.1.self_of_nhds.2 w







theorem surfTan_injective (h : IsNullNormalSurfaceAt S σ ℓ u₀) :
    Function.Injective (fderiv ℝ (surfRead (E := E) σ u₀) u₀) := by
  intro v w hvw
  by_contra hne
  have hpos := h.2.2.2.1 (v - w) (sub_ne_zero.2 hne)
  have h0 : surfTan (E := E) σ u₀ (v - w) = 0 := by simp [surfTan, map_sub, hvw]
  rw [h0] at hpos
  simp at hpos



























end SG32Spec

end SingularityLab.Geometry


