-- Prove2me | Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
-- name    : SingularityLab_C2ProofContext_Geometry_ChartChange
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:21:27.109762+00:00
-- url     : https://prove2.me/theorems/e4044f68-4b3d-5054-8168-0f03cc50d417
-- title:
--   Singularity Theorems II: ChartChange construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.ChartChange`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzMetric.ChartMap`, `SingularityLab.Geometry.LorentzMetric.ChartMap.V`, `SingularityLab.Geometry.LorentzMetric.ChartMap.casesOn`, `SingularityLab.Geometry.LorentzMetric.ChartMap.invertible`, `SingularityLab.Geometry.LorentzMetric.ChartMap.isOpen_V`, `SingularityLab.Geometry.LorentzMetric.ChartMap.maps`, `SingularityLab.Geometry.LorentzMetric.ChartMap.mk`, `SingularityLab.Geometry.LorentzMetric.ChartMap.mk.noConfusion`, `SingularityLab.Geometry.LorentzMetric.ChartMap.noConfusion`, `SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm`, `SingularityLab.Geometry.LorentzMetric.ChartMap.rec`, `SingularityLab.Geometry.LorentzMetric.ChartMap.recOn`, `SingularityLab.Geometry.LorentzMetric.ChartMap.smooth`, `SingularityLab.Geometry.LorentzMetric.ChartMap.φ`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/ChartChange.lean, retained whole commands within lines 39–56. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/ChartChange.lean#L39-L56. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame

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
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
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
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- A chart transition into the coordinate domain of `M`. -/
structure ChartMap where
  V : Set E
  isOpen_V : IsOpen V
  φ : E → E
  smooth : ∀ y ∈ V, ContDiffAt ℝ (⊤ : ℕ∞) φ y
  maps : ∀ y ∈ V, φ y ∈ M.U
  invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible

variable {M}

namespace ChartMap

variable (C : M.ChartMap)

/-- Pulled-back bilinear form `B(Lu, Lv)`. -/
noncomputable def pullForm (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E E ℝ).flip L) ∘L B ∘L L

















variable {C}





















end ChartMap

end LorentzMetric

end SingularityLab.Geometry


