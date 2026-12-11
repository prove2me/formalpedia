-- Prove2me | Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
-- name    : SingularityLab_C2ProofContext_Geometry_C2AlongDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:23:35.025234+00:00
-- url     : https://prove2.me/theorems/7d54f95c-53a5-52ea-a00e-5cb714f15a36
-- title:
--   Singularity Theorems II: C2AlongDefs construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2AlongDefs`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzMetricC2.IsJacobiField`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.casesOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.geod`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.mk`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.orthonormal`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.parallel`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.perp`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.rec`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.recOn`, `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.unit`, `SingularityLab.Geometry.LorentzSpacetimeC2.ricA`, `SingularityLab.Geometry.LorentzSpacetimeC2.tidalA`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2AlongDefs.lean, retained whole commands within lines 41–124. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2AlongDefs.lean#L41-L124. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs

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
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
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

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- Jacobi fields of an actual `C²` chart metric along a chart curve `γ` on `I`. -/
def IsJacobiField (γ J : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ J t ∧ DifferentiableAt ℝ (M.covD γ J) t ∧
    M.covD γ (M.covD γ J) t + M.riem (γ t) (J t) (deriv γ t) (deriv γ t) = 0

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]



namespace LorentzSpacetimeC2

variable [T2Space X] [SecondCountableTopology X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)





/-- `Ric(γ',γ')` along `γ` (preferred chart). -/
noncomputable def ricA (γ : ℝ → X) (t : ℝ) : ℝ :=
  (S.met (γ t)).ricci (chartAt E (γ t) (γ t)) (vel γ t) (vel γ t)











variable {d : ℕ}

/-- **Timelike parallel orthonormal frame** along a space-time geodesic. -/
structure IsTimelikeFrameAlong (γ : ℝ → X) (e : Fin d → ℝ → E) (I : Set ℝ) : Prop where
  geod : S.IsSpacetimeGeodesic γ I
  parallel : ∀ i, S.IsParallelAlong γ (e i) I
  unit : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = -1
  perp : ∀ t ∈ I, ∀ i, S.gA γ (vel γ) (e i) t = 0
  orthonormal : ∀ t ∈ I, ∀ i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0







/-- Full tidal matrix `K_ij = g(e_i, R(e_j,γ')γ')` along `γ` (same metric/connection/curvature). -/
noncomputable def tidalA (γ : ℝ → X) (e : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (S.riemA γ (e j) (vel γ) (vel γ)) t

end LorentzSpacetimeC2

end SingularityLab.Geometry


