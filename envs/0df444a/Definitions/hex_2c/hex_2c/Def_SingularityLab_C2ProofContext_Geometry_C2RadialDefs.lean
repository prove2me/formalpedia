-- Prove2me | Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
-- name    : SingularityLab_C2ProofContext_Geometry_C2RadialDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:28:58.926286+00:00
-- url     : https://prove2.me/theorems/2c2c50e2-9236-53da-8d3f-30b07f0bc9d0
-- title:
--   Singularity Theorems II: C2RadialDefs construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2RadialDefs`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.C1Along`, `SingularityLab.Geometry.LorentzSpacetimeC2.curveEnergyC2`, `SingularityLab.Geometry.LorentzSpacetimeC2.energyDensity`, `SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity`, `SingularityLab.Geometry.LorentzSpacetimeC2.indexForm`, `SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2`, `SingularityLab.Geometry.LorentzSpacetimeC2.radialCurve`, `SingularityLab.Geometry.LorentzSpacetimeC2.radialDom`, `SingularityLab.Geometry.LorentzSpacetimeC2.radialP`, `SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice`, `SingularityLab.Geometry.LorentzSpacetimeC2.radialU`, `SingularityLab.Geometry.LorentzSpacetimeC2.radialVar`, `SingularityLab.Geometry.LorentzSpacetimeC2.radialW`, `SingularityLab.Geometry.radialZeta`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2RadialDefs.lean, retained whole commands within lines 39–99. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2RadialDefs.lean#L39-L99. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs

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




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- `V` is `C¹` along `γ` on `I`: at every `t ∈ I` the representative in the fixed preferred
chart `chartAt E (γ t)` is `C¹` near `t`. -/
def C1Along (γ : ℝ → X) (V : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 1 (rep (chartAt E (γ t)) γ V) t

/-- The initial phase of the radial family in a fixed chart `e`. -/
noncomputable def radialZeta (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V : ℝ → E) (t : ℝ) :
    E × E :=
  (e (γ t), rep e γ V t)

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- (Construction) the actual radial variation `F(s,t) = maxGeo (γ t) (V t) 0 s`. -/
noncomputable def radialVar (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) : X :=
  S.maxGeo (γ t) (V t) 0 s

/-- (Construction) the maximal domain of the radial geodesic from `γ t`. -/
noncomputable def radialDom (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : Set ℝ :=
  S.maxDom (γ t) (V t) 0

/-- The `s`-curve `α_t = (s ↦ F(s,t))`. -/
noncomputable def radialCurve (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ → X :=
  fun s => S.radialVar γ V s t

/-- The `t`-slice `F_s = (t ↦ F(s,t))` (comparison curve). -/
noncomputable def radialSlice (γ : ℝ → X) (V : ℝ → E) (s : ℝ) : ℝ → X :=
  fun t => S.radialVar γ V s t

/-- `U_t(s) = vel (t' ↦ F(s,t')) t`, the actual `t` derivative of the same family. -/
noncomputable def radialU (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ → E :=
  fun s => vel (S.radialSlice γ V s) t

/-- `W_t(s) = vel α_t s`, the actual `s` velocity. -/
noncomputable def radialW (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ → E :=
  vel (S.radialCurve γ V t)

/-- `P_t(s) = D_s U_t(s)` along `α_t`. -/
noncomputable def radialP (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ → E :=
  S.covDA (S.radialCurve γ V t) (S.radialU γ V t)

/-- `e(s,t) = g(∂ₜF, ∂ₜF)` at `F(s,t)` (velocity energy density of the slice `F_s`). -/
noncomputable def energyDensity (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) : ℝ :=
  S.gA (S.radialSlice γ V s) (vel (S.radialSlice γ V s)) (vel (S.radialSlice γ V s)) t

/-- `q_V(t) = g(D_tV, D_tV) − g(R(V,γ')γ', V)`. -/
noncomputable def indexDensity (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ :=
  S.gA γ (S.covDA γ V) (S.covDA γ V) t - S.gA γ (S.riemA γ V (vel γ) (vel γ)) V t

/-- `I(V) = ∫_a^b q_V`. -/
noncomputable def indexForm (γ : ℝ → X) (V : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, S.indexDensity γ V t

/-- Normalized energy `½ ∫_a^b g(σ',σ')` of an actual curve. -/
noncomputable def curveEnergyC2 (σ : ℝ → X) (a b : ℝ) : ℝ :=
  (1 / 2) * ∫ t in a..b, S.gA σ (vel σ) (vel σ) t

/-- Proper time `∫_a^b √(−g(σ',σ'))` of an actual curve. -/
noncomputable def properTimeC2 (σ : ℝ → X) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))







end LorentzSpacetimeC2

end SingularityLab.Geometry


