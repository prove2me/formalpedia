-- Prove2me | Definitions.hex_a8.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_SG29Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG29Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:36:58.0267+00:00
-- url     : https://prove2.me/theorems/a84b6112-9853-54de-9806-2e4929c29d0e
-- title:
--   Singularity Theorems II: SG29Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG29Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG29Spec.CornerSurgeryProps`, `SingularityLab.Geometry.SG29Spec.LengthMaxIn`, `SingularityLab.Geometry.SG29Spec.threeSplice`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG29Spec.lean, retained whole commands within lines 64–111. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG29Spec.lean#L64-L111. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat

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
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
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
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §3 **length maximality inside an open set**: `c` is an actual finite piecewise future causal
curve on `[a,b]`, stays in `C`, and no actual finite piecewise future causal competitor in `C`
with the same two endpoints (arbitrary interval and parametrisation) is longer.  `C` may be `univ`;
no convexity, geodesic convexity or chronology condition is assumed.  This is not
`IsMaximalSpacetimeGeodesic`: the latter constrains the ODE domain at a fixed affine parameter and
makes no proper-time comparison. -/
def LengthMaxIn (S : LorentzSpacetimeC2 E X) (C : Set X) (c : ℝ → X) (a b : ℝ) : Prop :=
  S.IsPWFutureCausalC2 c a b ∧
  (∀ t ∈ Icc a b, c t ∈ C) ∧
  ∀ (d : ℝ → X) (u v : ℝ), S.IsPWFutureCausalC2 d u v →
    (∀ t ∈ Icc u v, d t ∈ C) → d u = c a → d v = c b →
    S.properTimeC2 d u v ≤ S.properTimeC2 c a b

/-- (Construction) §4 the three-piece candidate: the first original piece up to `a'`, the actual
radial reparametrised to `[a', b']`, and the second original piece from `b'`. -/
noncomputable def threeSplice (σ₀ r σ₁ : ℝ → X) (a' b' : ℝ) : ℝ → X :=
  fun t => if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t

/-- §4 **actual corner surgery at an arbitrary open `C`**: two actual `C¹` future causal pieces with
a common join, both entirely in `C`, and same-point actual velocities that are not positive
multiples, produce for every window `a < α < m < β < b` internal parameters `α < a' < m < b' < β`
and an actual future timelike radial `r` on `[0,1]` from `σ₀ a'` to `σ₁ b'`, entirely in `C`, with
the shortened chain strictly shorter than `r`; and the three-piece curve is an actual finite
piecewise future causal curve on the original `[a,b]`, stays in `C`, keeps the original endpoints,
agrees with `σ₀` on `[a,a']` and with `σ₁` on `[b',b]`, has the additive actual length and is
strictly longer than the original splice.  All of `a'`, `b'`, `r`, the chart and the comparison data
are outputs; `C`-containment of the radial is proved internally, not assumed. -/
def CornerSurgeryProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ), a < m → m < b →
    S.CCPiece σ₀ a m → S.CCPiece σ₁ m b → σ₀ m = σ₁ m →
    (∀ t ∈ Icc a m, σ₀ t ∈ C) → (∀ t ∈ Icc m b, σ₁ t ∈ C) →
    (∀ c : ℝ, 0 < c → vel (E := E) σ₁ m ≠ c • vel (E := E) σ₀ m) →
    ∀ α β : ℝ, a < α → α < m → m < β → β < b →
      ∃ (a' b' : ℝ) (r : ℝ → X),
        α < a' ∧ a' < m ∧ m < b' ∧ b' < β ∧
        S.TLPiece r 0 1 ∧ r 0 = σ₀ a' ∧ r 1 = σ₁ b' ∧
        (∀ t ∈ Icc (0 : ℝ) 1, r t ∈ C) ∧
        S.properTimeC2 σ₀ a' m + S.properTimeC2 σ₁ m b' < S.properTimeC2 r 0 1 ∧
        S.IsPWFutureCausalC2 (threeSplice σ₀ r σ₁ a' b') a b ∧
        (∀ t ∈ Icc a b, threeSplice σ₀ r σ₁ a' b' t ∈ C) ∧
        threeSplice σ₀ r σ₁ a' b' a = σ₀ a ∧
        threeSplice σ₀ r σ₁ a' b' b = σ₁ b ∧
        EqOn (threeSplice σ₀ r σ₁ a' b') σ₀ (Icc a a') ∧
        EqOn (threeSplice σ₀ r σ₁ a' b') σ₁ (Icc b' b) ∧
        S.properTimeC2 (threeSplice σ₀ r σ₁ a' b') a b
          = S.properTimeC2 σ₀ a a' + S.properTimeC2 r 0 1 + S.properTimeC2 σ₁ b' b ∧
        S.properTimeC2 (splice σ₀ σ₁ m) a b < S.properTimeC2 (threeSplice σ₀ r σ₁ a' b') a b











end SG29Spec

end SingularityLab.Geometry


