-- Prove2me | Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG27Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:30:44.349247+00:00
-- url     : https://prove2.me/theorems/925b045b-cdff-54bc-a7ec-f99d8521795d
-- title:
--   Singularity Theorems II: SG27Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG27Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG27Spec.LocalCausalDataProps`, `SingularityLab.Geometry.SG27Spec.LocalComparisonAt`, `SingularityLab.Geometry.SG27Spec.LocalConnectProps`, `SingularityLab.Geometry.SG27Spec.PWCausalCompareProps`, `SingularityLab.Geometry.SG27Spec.PWTimelikeCompareProps`, `SingularityLab.Geometry.SG27Spec.QDerivProps`, `SingularityLab.Geometry.SG27Spec.RadialMaxProps`, `SingularityLab.Geometry.SG27Spec.RadialVelocityProps`, `SingularityLab.Geometry.SG27Spec.SinglePieceCausalProps`, `SingularityLab.Geometry.SG27Spec.SinglePieceTimelikeProps`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG27Spec.lean, retained whole commands within lines 58–183. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG27Spec.lean#L58-L183. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec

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
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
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
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG27Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory SG26Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §4 **the same internal local data**: SG-26 blocks of the same actual `Exp` (log radius
`ro`), the two sets `U ⊆ R`, the future timelike constant field `T₀` on the outer ball, and the
same actual radial curve between points of `U` legal on `[0,1]` and staying in `R`. -/
def LocalCausalDataProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (p : X) (ρ κ ro ri : ℝ) (Φ : E → E → E) : Prop :=
  0 < ρ ∧ 0 < κ ∧ 0 < ri ∧ ri ≤ ro ∧ ro ≤ ρ ∧
  ExpDomainProps S e (e p) ρ κ ∧ ExpZeroProps S e (e p) ρ ∧ ExpLogProps S e (e p) ρ ro Φ ∧
  ExpRadialProps S e (e p) ρ ∧ ExpGaussProps S e he (e p) ρ κ ∧
  IsOpen (chartBallSet e (e p) ro) ∧ IsOpen (chartBallSet e (e p) ri) ∧
  p ∈ chartBallSet e (e p) ri ∧ chartBallSet e (e p) ri ⊆ chartBallSet e (e p) ro ∧
  (∀ y ∈ Metric.ball (e p) ro, S.coneT e he y (S.timeField e he (e p))) ∧
  ∀ x ∈ chartBallSet e (e p) ri, ∀ y ∈ chartBallSet e (e p) ri,
    logVec e Φ x y ∈ Metric.ball (0 : E) ρ ∧
    S.radialC e Φ x y 0 = x ∧ S.radialC e Φ x y 1 = y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, s ∈ S.domC e 0 (e x, logVec e Φ x y) ∧
      S.radialC e Φ x y s ∈ chartBallSet e (e p) ro

/-- §5 **actual radial velocity**: norm conservation, nonvanishing and the cone of `w` carried to
`P = D_v expRead(x,w) w` along the same actual geodesic `expCurve e x w`. -/
def RadialVelocityProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ρ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
    HasDerivAt (fun s => e (S.expCurve e x w s)) (fderiv ℝ (S.expRead e x) w w) 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      (S.metric e he).g (e (S.expCurve e x w s)) (deriv (fun r => e (S.expCurve e x w r)) s)
        (deriv (fun r => e (S.expCurve e x w r)) s) = (S.metric e he).g x w w ∧
      (w ≠ 0 → deriv (fun r => e (S.expCurve e x w r)) s ≠ 0)) ∧
    (S.metric e he).g (S.expRead e x w) (fderiv ℝ (S.expRead e x) w w)
      (fderiv ℝ (S.expRead e x) w w) = (S.metric e he).g x w w ∧
    (S.coneC0 e he x w → S.coneC0 e he (S.expRead e x w) (fderiv ℝ (S.expRead e x) w w)) ∧
    (S.coneC e he x w → S.coneC e he (S.expRead e x w) (fderiv ℝ (S.expRead e x) w w)) ∧
    (S.coneT e he x w → S.coneT e he (S.expRead e x w) (fderiv ℝ (S.expRead e x) w w))

/-- §5 **the analytic bridge** `Q′ = 2 g_e(η)(η′, P)` from the same `C¹` log and Gauss. -/
def QDerivProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ Metric.ball x₀ ro, ∀ (η : ℝ → E) (t : ℝ), η t ∈ Metric.ball x₀ ro →
    DifferentiableAt ℝ η t →
    HasDerivAt (fun s => (S.metric e he).g x (Φ x (η s)) (Φ x (η s)))
      (2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))) t

/-- §5 **single causal piece** (including null and zero velocities and a zero, null or timelike
initial log): closed-cone propagation, `Q` antitone and the actual integral comparison. -/
def SinglePieceCausalProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ro, ∀ (η : ℝ → E) (a b : ℝ), a ≤ b →
    (∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ ro ∧ ContDiffAt ℝ 1 η t ∧
      S.coneC0 e he (η t) (deriv η t)) →
    S.coneC0 e he (e x) (Φ (e x) (η a)) →
    (∀ t ∈ Icc a b, S.coneC0 e he (e x) (Φ (e x) (η t))) ∧
    AntitoneOn (fun t => (S.metric e he).g (e x) (Φ (e x) (η t)) (Φ (e x) (η t))) (Icc a b) ∧
    ∫ t in a..b, Real.sqrt (-((S.metric e he).g (η t) (deriv η t) (deriv η t))) ≤
      S.logRho e he Φ x (e.symm (η b)) - S.logRho e he Φ x (e.symm (η a))

/-- §5 **single timelike piece**: from the same closed initial cone (log zero, null or timelike),
the log is future timelike on `(a,b]`, with the same actual integral comparison. -/
def SinglePieceTimelikeProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ro, ∀ (η : ℝ → E) (a b : ℝ), a < b →
    (∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ ro ∧ ContDiffAt ℝ 1 η t ∧
      S.coneT e he (η t) (deriv η t)) →
    S.coneC0 e he (e x) (Φ (e x) (η a)) →
    (∀ t ∈ Ioc a b, S.coneT e he (e x) (Φ (e x) (η t))) ∧
    ∫ t in a..b, Real.sqrt (-((S.metric e he).g (η t) (deriv η t) (deriv η t))) ≤
      S.logRho e he Φ x (e.symm (η b)) - S.logRho e he Φ x (e.symm (η a))



/-- §6 **finite piecewise causal comparison** inside `R`. -/
def PWCausalCompareProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ro, ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b →
    (∀ t ∈ Icc a b, c t ∈ chartBallSet e x₀ ro) → S.logRel0 e he Φ x (c a) →
    (∀ t ∈ Icc a b, S.logRel0 e he Φ x (c t)) ∧
    AntitoneOn (fun t => S.logQ e he Φ x (c t)) (Icc a b) ∧
    S.properTimeC2 c a b ≤ S.logRho e he Φ x (c b) - S.logRho e he Φ x (c a) ∧
    (S.logRelT e he Φ x (c a) → S.logRelT e he Φ x (c b))

/-- §6 **finite piecewise timelike comparison** inside `R`. -/
def PWTimelikeCompareProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ro, ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureTimelikeC2 c a b →
    (∀ t ∈ Icc a b, c t ∈ chartBallSet e x₀ ro) → S.logRel0 e he Φ x (c a) →
    (∀ t ∈ Ioc a b, S.logRelT e he Φ x (c t)) ∧
    S.properTimeC2 c a b ≤ S.logRho e he Φ x (c b) - S.logRho e he Φ x (c a)

/-- §6 **local connection characterisation** on `U` (connections inside `R`). -/
def LocalConnectProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro ri : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ri, ∀ y ∈ chartBallSet e x₀ ri,
    (S.logRelT e he Φ x y ↔ S.ChronIn (chartBallSet e x₀ ro) x y) ∧
    (S.logRel0 e he Φ x y ↔ S.CausIn (chartBallSet e x₀ ro) x y)

/-- §6 **radial attainment and upper bound** in the finite piecewise class inside `R`. -/
def RadialMaxProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro ri : ℝ) (Φ : E → E → E) : Prop :=
  ∀ x ∈ chartBallSet e x₀ ri, ∀ y ∈ chartBallSet e x₀ ri, S.logRel0 e he Φ x y →
    S.radialC e Φ x y 0 = x ∧ S.radialC e Φ x y 1 = y ∧
    (∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ x y s ∈ chartBallSet e x₀ ro) ∧
    S.properTimeC2 (S.radialC e Φ x y) 0 1 = S.logRho e he Φ x y ∧
    (logVec e Φ x y ≠ 0 → S.CCPiece (S.radialC e Φ x y) 0 1) ∧
    (S.logRelT e he Φ x y → S.TLPiece (S.radialC e Φ x y) 0 1) ∧
    (logVec e Φ x y = 0 → x = y ∧ (∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ x y s = x) ∧
      S.properTimeC2 (S.radialC e Φ x y) 0 1 = 0) ∧
    ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b →
      (∀ t ∈ Icc a b, c t ∈ chartBallSet e x₀ ro) → c a = x → c b = y →
      S.properTimeC2 c a b ≤ S.logRho e he Φ x y

/-- All blocks for one chart, point and one `ρ, κ, ro, ri, Φ`. -/
def LocalComparisonAt (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (p : X) (ρ κ ro ri : ℝ) (Φ : E → E → E) : Prop :=
  LocalCausalDataProps S e he p ρ κ ro ri Φ ∧ RadialVelocityProps S e he (e p) ρ ∧
  QDerivProps S e he (e p) ro Φ ∧
  SinglePieceCausalProps S e he (e p) ro Φ ∧ SinglePieceTimelikeProps S e he (e p) ro Φ ∧
  PWCausalCompareProps S e he (e p) ro Φ ∧ PWTimelikeCompareProps S e he (e p) ro Φ ∧
  LocalConnectProps S e he (e p) ro ri Φ ∧ RadialMaxProps S e he (e p) ro ri Φ











end SG27Spec

end SingularityLab.Geometry


