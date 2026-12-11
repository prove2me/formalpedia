-- Prove2me | Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG26Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:30:10.122506+00:00
-- url     : https://prove2.me/theorems/9ea01ba4-695b-5736-98de-d27aa73104f9
-- title:
--   Singularity Theorems II: SG26Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG26Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG26Spec.ExpDomainProps`, `SingularityLab.Geometry.SG26Spec.ExpGaussProps`, `SingularityLab.Geometry.SG26Spec.ExpLogProps`, `SingularityLab.Geometry.SG26Spec.ExpRadialProps`, `SingularityLab.Geometry.SG26Spec.ExpZeroProps`, `SingularityLab.Geometry.SG26Spec.UniformLocalExp`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG26Spec.lean, retained whole commands within lines 56–179. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG26Spec.lean#L56-L179. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs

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
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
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

namespace SG26Spec

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §4.1–4.2 **common actual domain** of the same family on `J × B(x₀,ρ) × B(0,ρ)`. -/
def ExpDomainProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E) (x₀ : E)
    (ρ κ : ℝ) : Prop :=
  Metric.ball x₀ ρ ⊆ e.target ∧
  (∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ,
    (∀ t ∈ Ioo (-κ) (1 + κ), t ∈ S.domC e 0 (x, v) ∧ S.expCurve e x v t ∈ e.source) ∧
    S.IsSpacetimeGeodesic (S.expCurve e x v) (Ioo (-κ) (1 + κ)) ∧
    S.expCurve e x v 0 = e.symm x ∧
    e (S.expCurve e x v 0) = x ∧ deriv (fun τ => e (S.expCurve e x v τ)) 0 = v ∧
    S.expPoint e x v ∈ e.source) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × (E × E) =>
      (e (S.expCurve e q.2.1 q.2.2 q.1), deriv (fun τ => e (S.expCurve e q.2.1 q.2.2 τ)) q.1))
    (Ioo (-κ) (1 + κ) ×ˢ (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ)) ∧
  ContinuousOn (fun q : ℝ × (E × E) => S.expCurve e q.2.1 q.2.2 q.1)
    (Ioo (-κ) (1 + κ) ×ˢ (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ)) ∧
  ContDiffOn ℝ 1 (fun z : E × E => S.expRead e z.1 z.2)
    (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ)

/-- §4.3–4.4 **zero section**: actual values and actual Fréchet derivatives at every `(x, 0)`;
the two-point map has the actual shear derivative, an actual continuous linear equivalence. -/
def ExpZeroProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E) (x₀ : E)
    (ρ : ℝ) : Prop :=
  (∀ x ∈ Metric.ball x₀ ρ,
    S.expPoint e x 0 = e.symm x ∧ S.expRead e x 0 = x ∧
    HasFDerivAt (fun z : E × E => S.expRead e z.1 z.2)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x, 0) ∧
    HasFDerivAt (S.expRead e x) (ContinuousLinearMap.id ℝ E) 0 ∧
    HasFDerivAt (S.endPair e)
      ((ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)) (x, 0)) ∧
  ∃ L : (E × E) ≃L[ℝ] (E × E),
    (L : E × E →L[ℝ] E × E) = (ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) ∧
    ∀ w : E × E, L.symm w = (w.1, w.2 - w.1)

/-- §5 **two-point local inverse** (output data `r`, `Φ`): fibrewise injectivity and actual
invertible fibre derivative on `B(0,ρ)`, the jointly `C¹` log on `B(x₀,r)²` reading back the
actual endpoint, its diagonal values/derivatives, and the explicit local uniqueness range. -/
def ExpLogProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E) (x₀ : E)
    (ρ r : ℝ) (Φ : E → E → E) : Prop :=
  0 < r ∧ r ≤ ρ ∧
  (∀ x ∈ Metric.ball x₀ ρ, InjOn (S.expRead e x) (Metric.ball (0 : E) ρ) ∧
    ∀ v ∈ Metric.ball (0 : E) ρ,
      HasFDerivAt (S.expRead e x) (fderiv ℝ (S.expRead e x) v) v ∧
      ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ (S.expRead e x) v) ∧
  (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
    Φ x y ∈ Metric.ball (0 : E) ρ ∧ S.expRead e x (Φ x y) = y ∧
      S.expPoint e x (Φ x y) = e.symm y) ∧
  ContDiffOn ℝ 1 (fun w : E × E => Φ w.1 w.2) (Metric.ball x₀ r ×ˢ Metric.ball x₀ r) ∧
  (∀ x ∈ Metric.ball x₀ r, Φ x x = 0) ∧
  (∀ x ∈ Metric.ball x₀ r, ∀ v ∈ Metric.ball (0 : E) ρ, S.expRead e x v ∈ Metric.ball x₀ r →
    Φ x (S.expRead e x v) = v) ∧
  (∀ x ∈ Metric.ball x₀ r,
    HasFDerivAt (fun w : E × E => Φ w.1 w.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x, x) ∧
    HasFDerivAt (Φ x) (ContinuousLinearMap.id ℝ E) x)

/-- §6 **actual radial rescaling** of the same family and the actual radial derivative at `1`. -/
def ExpRadialProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E) (x₀ : E)
    (ρ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ,
    (∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Metric.ball (0 : E) ρ ∧
      S.expCurve e x v t = S.expPoint e x (t • v) ∧
      e (S.expCurve e x v t) = S.expRead e x (t • v)) ∧
    (∃ δ > (0 : ℝ), ∀ t ∈ Ioo (1 - δ) (1 + δ), t • v ∈ Metric.ball (0 : E) ρ ∧
      S.expCurve e x v t = S.expPoint e x (t • v) ∧
      e (S.expCurve e x v t) = S.expRead e x (t • v)) ∧
    (fun t => e (S.expCurve e x v t)) =ᶠ[𝓝 1] (fun t => S.expRead e x (t • v)) ∧
    HasDerivAt (fun t => e (S.expCurve e x v t)) (fderiv ℝ (S.expRead e x) v v) 1

/-- §6 **Gauss lemma of the same actual endpoint map**, through the actual initial-value Jacobi
field of the data curve `s ↦ v + s•u` and its actual pairing with the radial velocity. -/
def ExpGaussProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ρ κ : ℝ) : Prop :=
  ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ u : E,
    S.IsJacobiAlong (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))
      (Ioo (-κ) (1 + κ)) ∧
    rep e (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u)) 0 = 0 ∧
    rep e (S.expCurve e x v)
      (S.covDA (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))) 0 = u ∧
    rep e (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u)) 1 =
      fderiv ℝ (S.expRead e x) v u ∧
    rep e (S.expCurve e x v) (vel (S.expCurve e x v)) 0 = v ∧
    rep e (S.expCurve e x v) (vel (S.expCurve e x v)) 1 = fderiv ℝ (S.expRead e x) v v ∧
    (∀ t ∈ Ioo (-κ) (1 + κ),
      S.gA (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))
        (vel (S.expCurve e x v)) t = t * (S.metric e he).g x u v) ∧
    (S.metric e he).g (S.expRead e x v) (fderiv ℝ (S.expRead e x) v u)
        (fderiv ℝ (S.expRead e x) v v) = (S.metric e he).g x u v











/-- **Main root** (§4–§6): for every actual `C²` space-time, atlas chart and point, one common
`ρ, κ`, one radius `r` and one log `Φ` carrying all blocks for the same actual `expRead`. -/
def UniformLocalExp (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ e.source,
    ∃ (ρ κ r : ℝ) (Φ : E → E → E), 0 < ρ ∧ 0 < κ ∧
      ExpDomainProps S e (e p) ρ κ ∧ ExpZeroProps S e (e p) ρ ∧ ExpLogProps S e (e p) ρ r Φ ∧
      ExpRadialProps S e (e p) ρ ∧ ExpGaussProps S e he (e p) ρ κ



end SG26Spec

end SingularityLab.Geometry


