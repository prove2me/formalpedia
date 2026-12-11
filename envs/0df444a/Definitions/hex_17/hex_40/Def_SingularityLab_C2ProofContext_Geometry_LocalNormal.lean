-- Prove2me | Definitions.hex_17.hex_40.Def_SingularityLab_C2ProofContext_Geometry_LocalNormal
-- name    : SingularityLab_C2ProofContext_Geometry_LocalNormal
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:28:11.924992+00:00
-- url     : https://prove2.me/theorems/17400e68-f347-53b1-bf66-d6e7fab49a3d
-- title:
--   Singularity Theorems II: LocalNormal construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.LocalNormal`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzMetric.UNData`, `SingularityLab.Geometry.LorentzMetric.UNData.casesOn`, `SingularityLab.Geometry.LorentzMetric.UNData.dinj`, `SingularityLab.Geometry.LorentzMetric.UNData.dom`, `SingularityLab.Geometry.LorentzMetric.UNData.exp_Φ`, `SingularityLab.Geometry.LorentzMetric.UNData.inj`, `SingularityLab.Geometry.LorentzMetric.UNData.mk`, `SingularityLab.Geometry.LorentzMetric.UNData.mk.noConfusion`, `SingularityLab.Geometry.LorentzMetric.UNData.noConfusion`, `SingularityLab.Geometry.LorentzMetric.UNData.r`, `SingularityLab.Geometry.LorentzMetric.UNData.r_le`, `SingularityLab.Geometry.LorentzMetric.UNData.r_pos`, `SingularityLab.Geometry.LorentzMetric.UNData.rec`, `SingularityLab.Geometry.LorentzMetric.UNData.recOn`, `SingularityLab.Geometry.LorentzMetric.UNData.smooth`, `SingularityLab.Geometry.LorentzMetric.UNData.Φ`, `SingularityLab.Geometry.LorentzMetric.UNData.Φ_mem`, `SingularityLab.Geometry.LorentzMetric.UNData.ρ`, `SingularityLab.Geometry.LorentzMetric.UNData.ρ_pos`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/LocalNormal.lean, retained whole commands within lines 236–254. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/LocalNormal.lean#L236-L254. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_91.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_ChartCausal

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
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.PW
end SingularityLab.Geometry.PW
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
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
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzSpacetime.C1At
end SingularityLab.Geometry.LorentzSpacetime.C1At
namespace SingularityLab.Geometry.LorentzSpacetime.CCone
end SingularityLab.Geometry.LorentzSpacetime.CCone
namespace SingularityLab.Geometry.LorentzSpacetime.Caus
end SingularityLab.Geometry.LorentzSpacetime.Caus
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.Chron
end SingularityLab.Geometry.LorentzSpacetime.Chron
namespace SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
end SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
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
namespace SingularityLab.Geometry.LorentzSpacetime.PW
end SingularityLab.Geometry.LorentzSpacetime.PW
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.TCone
end SingularityLab.Geometry.LorentzSpacetime.TCone
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}

























/-- **Uniform normal data** at `x₀` for the chart metric `M`: every `x` near `x₀` has its
exponential map defined and injective (with injective differential) on the ball `B(0,ρ)`, and any
two points `x, y` of `W = B(x₀, r)` are joined by the radial geodesic `expC x (s • Φ x y)`,
`Φ` being smooth on `W × W`. -/
structure UNData (M : LorentzMetric E) (x₀ : E) where
  ρ : ℝ
  ρ_pos : 0 < ρ
  r : ℝ
  r_pos : 0 < r
  r_le : r ≤ ρ
  dom : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball (0 : E) ρ, ((1 : ℝ), (x, w)) ∈ M.flowDom
  inj : ∀ x ∈ Metric.ball x₀ ρ, InjOn (M.expC x) (Metric.ball (0 : E) ρ)
  dinj : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
    Function.Injective (fderiv ℝ (M.expC x) w)
  Φ : E → E → E
  Φ_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball (0 : E) ρ
  exp_Φ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : E × E => Φ q.1 q.2)
    (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)











end LorentzMetric

end SingularityLab.Geometry


