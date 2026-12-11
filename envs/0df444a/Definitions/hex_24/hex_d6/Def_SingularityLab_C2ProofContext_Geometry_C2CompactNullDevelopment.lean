-- Prove2me | Definitions.hex_24.hex_d6.Def_SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
-- name    : SingularityLab_C2ProofContext_Geometry_C2CompactNullDevelopment
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:46:51.548998+00:00
-- url     : https://prove2.me/theorems/24d6f24e-5435-5482-b8b9-fe28fe09c32f
-- title:
--   Singularity Theorems II: C2CompactNullDevelopment construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2CompactNullDevelopment`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.casesOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.into`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.mk.noConfusion`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.noConfusion`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.offset`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.positive`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.rec`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.recOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.scalar`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.Realization.scale`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.boundary`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.casesOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.causal`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.cont`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.geo`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.graph`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mk.noConfusion`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.mono`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.noConfusion`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.null`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.rec`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.recOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.u`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.uv`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.v`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.v_nonpos`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.window`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.γ`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.θ`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.κ`, `SingularityLab.Geometry.LorentzSpacetimeC2.C2BoundaryArcChart.κ_pos`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2CompactNullDevelopment.lean, retained whole commands within lines 27–78. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2CompactNullDevelopment.lean#L27-L78. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UnitInterval
import Definitions.hex_6f.hex_83.Def_SingularityLab_C2ProofContext_Geometry_C2BoundaryLocalNull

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
namespace SingularityLab.Geometry.C2ChartBall
end SingularityLab.Geometry.C2ChartBall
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
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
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
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.MatrixODE.PlateauAverageNonneg
end SingularityLab.MatrixODE.PlateauAverageNonneg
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
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Caus
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
end SingularityLab.Geometry.LorentzSpacetimeC2.C2Chron
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
end SingularityLab.Geometry.LorentzSpacetimeC2.CausIn
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
end SingularityLab.Geometry.LorentzSpacetimeC2.ChronIn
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
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.C2LocalChart.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk




set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {A : Set X} {c : ℝ → X}

/-- Unbundled actual local arc witnesses, with their actual geometric facts. -/
structure C2BoundaryArcChart (S : LorentzSpacetimeC2 E X) (A : Set X) (c : ℝ → X) where
  u : ℝ
  v : ℝ
  κ : ℝ
  γ : ℝ → X
  θ : ℝ → ℝ
  κ_pos : 0 < κ
  uv : u < v
  v_nonpos : v ≤ 0
  cont : ContinuousOn θ (Icc u v)
  mono : StrictMonoOn θ (Icc u v)
  graph : ∀ s ∈ Icc u v, θ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ (θ s)
  geo : S.IsSpacetimeGeodesic γ (Ioo (-κ) (1 + κ))
  causal : S.CCPiece γ 0 1
  null : ∀ s ∈ Icc (0 : ℝ) 1, S.gA γ (vel γ) (vel γ) s = 0
  boundary : γ '' Icc (0 : ℝ) 1 ⊆ frontier (S.C2IFut A)

namespace C2BoundaryArcChart
variable (q : C2BoundaryArcChart S A c)

/-- An open original-parameter window, including 0 when the arc ends at 0. -/
def window : Set ℝ := Ioo q.u (if q.v = 0 then 1 else q.v)







/-- Entire actual open arc domain positively realized in one fixed maxGeo. -/
structure Realization (p₀ : X) (v₀ : E) where
  scale : ℝ
  offset : ℝ
  positive : 0 < scale
  into : ∀ r ∈ Ioo (-q.κ) (1 + q.κ),
    scale * r + offset ∈ S.maxDom p₀ v₀ 0 ∧
      q.γ r = S.maxGeo p₀ v₀ 0 (scale * r + offset)

namespace Realization
variable {q} {p₀ : X} {v₀ : E} (R : q.Realization p₀ v₀)

def scalar : ℝ → ℝ := fun s => R.scale * q.θ s + R.offset






end Realization


end C2BoundaryArcChart











end LorentzSpacetimeC2
end SingularityLab.Geometry


