-- Prove2me | Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
-- name    : SingularityLab_C2ProofContext_Geometry_Spacetime
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:21:58.441633+00:00
-- url     : https://prove2.me/theorems/1893d7b6-4db4-5fda-bd3c-f8979064b990
-- title:
--   Singularity Theorems II: Spacetime construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.Spacetime`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzSpacetime`, `SingularityLab.Geometry.LorentzSpacetime.casesOn`, `SingularityLab.Geometry.LorentzSpacetime.compat`, `SingularityLab.Geometry.LorentzSpacetime.domain`, `SingularityLab.Geometry.LorentzSpacetime.metric`, `SingularityLab.Geometry.LorentzSpacetime.mk`, `SingularityLab.Geometry.LorentzSpacetime.mk.noConfusion`, `SingularityLab.Geometry.LorentzSpacetime.noConfusion`, `SingularityLab.Geometry.LorentzSpacetime.rec`, `SingularityLab.Geometry.LorentzSpacetime.recOn`, `SingularityLab.Geometry.LorentzSpacetime.timeField`, `SingularityLab.Geometry.LorentzSpacetime.timeField_compat`, `SingularityLab.Geometry.LorentzSpacetime.timeField_cont`, `SingularityLab.Geometry.LorentzSpacetime.timeField_timelike`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/Spacetime.lean, retained whole commands within lines 144–164. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/Spacetime.lean#L144-L164. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime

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
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric











end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]



variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]







/-- **Smooth Lorentz space-time** (smooth version; `C^∞` metric). -/
structure LorentzSpacetime (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type*) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
    [Fact (Module.finrank ℝ E = 4)] where
  /-- the metric read in a chart -/
  metric : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → LorentzMetric E
  domain : ∀ e he, (metric e he).U = e.target
  /-- compatibility on overlaps -/
  compat : ∀ e he e' he', ∀ y ∈ (transition e e').source,
    (metric e he).g y =
      LorentzMetric.ChartMap.pullForm ((metric e' he').g (transition e e' y))
        (fderiv ℝ (transition e e') y)
  /-- time orientation read in a chart -/
  timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E
  timeField_timelike : ∀ e he, ∀ y ∈ e.target, (metric e he).g y (timeField e he y) (timeField e he y) < 0
  timeField_cont : ∀ e he, ContinuousOn (timeField e he) e.target
  timeField_compat : ∀ e he e' he', ∀ y ∈ (transition e e').source,
    (metric e' he').g (transition e e' y) (timeField e' he' (transition e e' y))
      (fderiv ℝ (transition e e') y (timeField e he y)) < 0

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

















end LorentzSpacetime







end SingularityLab.Geometry


