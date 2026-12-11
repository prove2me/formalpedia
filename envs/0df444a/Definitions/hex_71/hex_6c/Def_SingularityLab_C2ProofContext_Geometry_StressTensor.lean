-- Prove2me | Definitions.hex_71.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_StressTensor
-- name    : SingularityLab_C2ProofContext_Geometry_StressTensor
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:23:23.356286+00:00
-- url     : https://prove2.me/theorems/716cbd12-3136-5cab-86b5-f75d7750b8e9
-- title:
--   Singularity Theorems II: StressTensor construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.StressTensor`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.StressTensorField`, `SingularityLab.Geometry.StressTensorField.T`, `SingularityLab.Geometry.StressTensorField.casesOn`, `SingularityLab.Geometry.StressTensorField.compat`, `SingularityLab.Geometry.StressTensorField.mk`, `SingularityLab.Geometry.StressTensorField.mk.noConfusion`, `SingularityLab.Geometry.StressTensorField.noConfusion`, `SingularityLab.Geometry.StressTensorField.rec`, `SingularityLab.Geometry.StressTensorField.recOn`, `SingularityLab.Geometry.StressTensorField.symm`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/StressTensor.lean, retained whole commands within lines 24–36. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/StressTensor.lean#L24-L36. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along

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
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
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

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **A symmetric stress-energy field in the atlas.** -/
structure StressTensorField (X : Type*) [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))] where
  /-- the bilinear form read in a chart -/
  T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ
  /-- symmetry in each chart -/
  symm : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
    T e he y u v = T e he y v u
  /-- overlap compatibility: `T` transforms by the Jacobian pullback -/
  compat : ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (y : E), y ∈ (transition e e').source →
    T e he y = LorentzMetric.ChartMap.pullForm (T e' he' (transition e e' y))
      (fderiv ℝ (transition e e') y)

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)


















variable (T : StressTensorField (E := E) (X := X))


















end LorentzSpacetime

end SingularityLab.Geometry


