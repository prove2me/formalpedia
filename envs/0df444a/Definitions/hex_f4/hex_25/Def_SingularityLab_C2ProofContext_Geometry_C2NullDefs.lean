-- Prove2me | Definitions.hex_f4.hex_25.Def_SingularityLab_C2ProofContext_Geometry_C2NullDefs
-- name    : SingularityLab_C2ProofContext_Geometry_C2NullDefs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:30:34.581374+00:00
-- url     : https://prove2.me/theorems/f425f766-f011-5264-b5fa-2363022a631a
-- title:
--   Singularity Theorems II: C2NullDefs construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2NullDefs`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzSpacetimeC2.auxEnergy`, `SingularityLab.Geometry.LorentzSpacetimeC2.auxVar`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrDensity`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrEnergy`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrH0`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrH1`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrH2`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrPrim`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrSlice`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrSlope`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrVar`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrZ0`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrZ1`, `SingularityLab.Geometry.LorentzSpacetimeC2.corrZ2`, `SingularityLab.Geometry.auxField`, `SingularityLab.Geometry.corrField`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2NullDefs.lean, retained whole commands within lines 31–95. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2NullDefs.lean#L31-L95. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs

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

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- (Input) the field `V + u Z` for a fixed real parameter `u`. -/
def auxField (V Z : ℝ → E) (u : ℝ) : ℝ → E := fun r => V r + u • Z r

/-- (Input) the correction field `Z = −h L`. -/
def corrField (L : ℝ → E) (h : ℝ → ℝ) (t : ℝ) : E := -(h t) • L t

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- (Construction) the corrected family `corrVar(s,t) = radialVar γ (V + (s/2) Z) s t`. -/
noncomputable def corrVar (γ : ℝ → X) (V Z : ℝ → E) (s t : ℝ) : X :=
  S.radialVar γ (fun r => V r + (s / 2) • Z r) s t

/-- The `t`-slice of the corrected family. -/
noncomputable def corrSlice (γ : ℝ → X) (V Z : ℝ → E) (s : ℝ) : ℝ → X :=
  fun t => S.corrVar γ V Z s t

/-- The actual energy density `g(σ_s', σ_s')` of the corrected slice. -/
noncomputable def corrEnergy (γ : ℝ → X) (V Z : ℝ → E) (s t : ℝ) : ℝ :=
  S.gA (S.corrSlice γ V Z s) (vel (S.corrSlice γ V Z s)) (vel (S.corrSlice γ V Z s)) t

/-- The coefficient `Q(t) = q_V(t) + g(D_tZ, γ')`. -/
noncomputable def corrDensity (γ : ℝ → X) (V Z : ℝ → E) (t : ℝ) : ℝ :=
  S.indexDensity γ V t + S.gA γ (S.covDA γ Z) (vel γ) t

/-- (Construction) the auxiliary family `G(r,u,t) = radialVar γ (V + u Z) r t`. -/
noncomputable def auxVar (γ : ℝ → X) (V Z : ℝ → E) (r u t : ℝ) : X :=
  S.radialVar γ (auxField V Z u) r t

/-- The auxiliary energy `e(r,u,t) = g(∂ₜG, ∂ₜG)`. -/
noncomputable def auxEnergy (γ : ℝ → X) (V Z : ℝ → E) (r u t : ℝ) : ℝ :=
  S.energyDensity γ (auxField V Z u) r t

/-- The slope `c = (I₀ + I₁ + I₂) / (b − a)` of the three-piece broken field. -/
noncomputable def corrSlope (γ : ℝ → X) (V₀ V₁ V₂ : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ :=
  (S.indexForm γ V₀ a m₁ + S.indexForm γ V₁ m₁ m₂ + S.indexForm γ V₂ m₂ b) / (b - a)

/-- The primitive `h(t) = H + ∫_τ^t (c − q_V)`. -/
noncomputable def corrPrim (γ : ℝ → X) (V : ℝ → E) (c H τ : ℝ) (t : ℝ) : ℝ :=
  H + ∫ r in τ..t, (c - S.indexDensity γ V r)

/-- First cumulative primitive `h₀(t) = ∫_a^t (c − q₀)`. -/
noncomputable def corrH0 (γ : ℝ → X) (V₀ V₁ V₂ : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → ℝ :=
  S.corrPrim γ V₀ (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) 0 a

/-- Second cumulative primitive `h₁(t) = h₀(m₁) + ∫_{m₁}^t (c − q₁)`. -/
noncomputable def corrH1 (γ : ℝ → X) (V₀ V₁ V₂ : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → ℝ :=
  S.corrPrim γ V₁ (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) (S.corrH0 γ V₀ V₁ V₂ a m₁ m₂ b m₁) m₁

/-- Third cumulative primitive `h₂(t) = h₁(m₂) + ∫_{m₂}^t (c − q₂)`. -/
noncomputable def corrH2 (γ : ℝ → X) (V₀ V₁ V₂ : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → ℝ :=
  S.corrPrim γ V₂ (S.corrSlope γ V₀ V₁ V₂ a m₁ m₂ b) (S.corrH1 γ V₀ V₁ V₂ a m₁ m₂ b m₂) m₂

/-- First correction `Z₀ = −h₀ L`. -/
noncomputable def corrZ0 (γ : ℝ → X) (V₀ V₁ V₂ L : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → E :=
  corrField L (S.corrH0 γ V₀ V₁ V₂ a m₁ m₂ b)

/-- Second correction `Z₁ = −h₁ L`. -/
noncomputable def corrZ1 (γ : ℝ → X) (V₀ V₁ V₂ L : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → E :=
  corrField L (S.corrH1 γ V₀ V₁ V₂ a m₁ m₂ b)

/-- Third correction `Z₂ = −h₂ L`. -/
noncomputable def corrZ2 (γ : ℝ → X) (V₀ V₁ V₂ L : ℝ → E) (a m₁ m₂ b : ℝ) : ℝ → E :=
  corrField L (S.corrH2 γ V₀ V₁ V₂ a m₁ m₂ b)

end LorentzSpacetimeC2

end SingularityLab.Geometry


