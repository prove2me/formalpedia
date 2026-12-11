-- Prove2me | Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
-- name    : SingularityLab_C2ProofContext_Geometry_SG28Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:31:23.236276+00:00
-- url     : https://prove2.me/theorems/d799f39b-f11b-57a6-8dcb-0228d7576777
-- title:
--   Singularity Theorems II: SG28Spec construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.SG28Spec`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.SG28Spec.CornerStrictProps`, `SingularityLab.Geometry.SG28Spec.SpliceProps`, `SingularityLab.Geometry.SG28Spec.splice`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG28Spec.lean, retained whole commands within lines 61–104. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG28Spec.lean#L61-L104. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec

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
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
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

namespace SG28Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- (Construction) the actual splice `if t ≤ m then σ₀ t else σ₁ t`.  It is a total plain
function; the join value at `m` is the left piece's value, and no derivative at `m` is assumed or
produced. -/
noncomputable def splice (σ₀ σ₁ : ℝ → X) (m : ℝ) : ℝ → X := fun t => if t ≤ m then σ₀ t else σ₁ t




/-- §3 **actual splice of two causal pieces**: agreement with each piece on its closed interval,
the finite piecewise causal structure of the splice on the whole interval, its actual endpoints
and the additive actual proper time. -/
def SpliceProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ), a < m → m < b →
    S.CCPiece σ₀ a m → S.CCPiece σ₁ m b → σ₀ m = σ₁ m →
    EqOn (splice σ₀ σ₁ m) σ₀ (Icc a m) ∧ EqOn (splice σ₀ σ₁ m) σ₁ (Icc m b) ∧
    S.IsPWFutureCausalC2 (splice σ₀ σ₁ m) a b ∧
    splice σ₀ σ₁ m a = σ₀ a ∧ splice σ₀ σ₁ m b = σ₁ b ∧
    S.properTimeC2 (splice σ₀ σ₁ m) a b
      = S.properTimeC2 σ₀ a m + S.properTimeC2 σ₁ m b

/-- §4 **strict corner comparison** for two actual `C¹` future causal pieces inside `R` with the
same join point and same-point actual velocities that are not positive multiples: the actual
splice length is the sum of the piece lengths, is strictly smaller than `rho_x(y)`, `RelT(x,y)`
holds, and the same actual radial curve from `x` to `y` is an actual future timelike `C¹` piece
on `[0,1]`, stays in `R`, and has actual length exactly `rho_x(y)`. -/
def CornerStrictProps (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) (x₀ : E) (ro ri : ℝ) (Φ : E → E → E) : Prop :=
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ), a < m → m < b →
    S.CCPiece σ₀ a m → S.CCPiece σ₁ m b → σ₀ m = σ₁ m →
    (∀ t ∈ Icc a m, σ₀ t ∈ chartBallSet e x₀ ro) →
    (∀ t ∈ Icc m b, σ₁ t ∈ chartBallSet e x₀ ro) →
    σ₀ a ∈ chartBallSet e x₀ ri → σ₁ b ∈ chartBallSet e x₀ ri →
    σ₀ a ≠ σ₀ m → σ₁ m ≠ σ₁ b →
    (∀ c : ℝ, 0 < c → vel (E := E) σ₁ m ≠ c • vel (E := E) σ₀ m) →
    S.IsPWFutureCausalC2 (splice σ₀ σ₁ m) a b ∧
    S.properTimeC2 (splice σ₀ σ₁ m) a b
      = S.properTimeC2 σ₀ a m + S.properTimeC2 σ₁ m b ∧
    S.properTimeC2 (splice σ₀ σ₁ m) a b < S.logRho e he Φ (σ₀ a) (σ₁ b) ∧
    S.logRelT e he Φ (σ₀ a) (σ₁ b) ∧
    S.TLPiece (S.radialC e Φ (σ₀ a) (σ₁ b)) 0 1 ∧
    S.properTimeC2 (S.radialC e Φ (σ₀ a) (σ₁ b)) 0 1 = S.logRho e he Φ (σ₀ a) (σ₁ b) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, S.radialC e Φ (σ₀ a) (σ₁ b) t ∈ chartBallSet e x₀ ro











end SG28Spec

end SingularityLab.Geometry


