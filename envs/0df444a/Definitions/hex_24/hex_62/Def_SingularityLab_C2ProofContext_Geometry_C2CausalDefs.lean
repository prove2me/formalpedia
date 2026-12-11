-- Prove2me | Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
-- name    : SingularityLab_C2ProofContext_Geometry_C2CausalDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:29:29.510796+00:00
-- url     : https://prove2.me/theorems/246250c3-36a1-5a12-9595-20a3b1c60883
-- title:
--   Singularity Theorems II: C2CausalDefs construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2CausalDefs`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzSpacetimeC2.coneC`, `SingularityLab.Geometry.LorentzSpacetimeC2.coneC0`, `SingularityLab.Geometry.LorentzSpacetimeC2.coneT`, `SingularityLab.Geometry.LorentzSpacetimeC2.logQ`, `SingularityLab.Geometry.LorentzSpacetimeC2.logRel0`, `SingularityLab.Geometry.LorentzSpacetimeC2.logRelT`, `SingularityLab.Geometry.LorentzSpacetimeC2.logRho`, `SingularityLab.Geometry.LorentzSpacetimeC2.radialC`, `SingularityLab.Geometry.chartBallSet`, `SingularityLab.Geometry.logVec`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2CausalDefs.lean, retained whole commands within lines 44–112. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2CausalDefs.lean#L44-L112. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs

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
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk




namespace SingularityLab.Geometry

open Set



/-- (Construction) `e.source ∩ e⁻¹ B(x₀, r)`. -/
def chartBallSet {E : Type*} [NormedAddCommGroup E] {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X E) (x₀ : E) (r : ℝ) : Set X :=
  e.source ∩ e ⁻¹' Metric.ball x₀ r

/-- (Construction) the radial log vector `w_x(y) = Φ(e x, e y)`. -/
def logVec {E : Type*} {X : Type*} (e : X → E) (Φ : E → E → E) (x y : X) : E := Φ (e x) (e y)

namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

/-- (Construction) actual future timelike cone of the chart `e` at the reading `y`. -/
def coneT (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y v : E) : Prop :=
  (S.metric e he).g y v v < 0 ∧ (S.metric e he).g y (S.timeField e he y) v < 0

/-- (Construction) actual closed future cone (including `0`) of the chart `e` at `y`. -/
def coneC0 (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y v : E) : Prop :=
  (S.metric e he).g y v v ≤ 0 ∧ (S.metric e he).g y (S.timeField e he y) v ≤ 0

/-- (Construction) actual nonzero closed future cone of the chart `e` at `y`. -/
def coneC (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y v : E) : Prop :=
  v ≠ 0 ∧ S.coneC0 e he y v












/-- (Construction) `Q_x(y) = g_e(e x)(w_x(y), w_x(y))`. -/
noncomputable def logQ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (Φ : E → E → E)
    (x y : X) : ℝ :=
  (S.metric e he).g (e x) (logVec e Φ x y) (logVec e Φ x y)

/-- (Construction) `rho_x(y) = √(-Q_x(y))` (meaningful as radial proper time only under a cone
condition; `Real.sqrt` of a negative number is `0`). -/
noncomputable def logRho (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (Φ : E → E → E)
    (x y : X) : ℝ :=
  Real.sqrt (-(S.logQ e he Φ x y))

/-- (Construction) `Rel0(x,y) = CC0_e(e x, w_x(y))`. -/
def logRel0 (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (Φ : E → E → E) (x y : X) :
    Prop :=
  S.coneC0 e he (e x) (logVec e Φ x y)

/-- (Construction) `RelT(x,y) = CT_e(e x, w_x(y))`. -/
def logRelT (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (Φ : E → E → E) (x y : X) :
    Prop :=
  S.coneT e he (e x) (logVec e Φ x y)

/-- (Construction) the actual radial curve `s ↦ expCurve e (e x) w_x(y) s`. -/
noncomputable def radialC (e : OpenPartialHomeomorph X E) (Φ : E → E → E) (x y : X) : ℝ → X :=
  S.expCurve e (e x) (logVec e Φ x y)





end LorentzSpacetimeC2

end SingularityLab.Geometry


