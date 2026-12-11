-- Prove2me | Definitions.hex_69.hex_1c.Def_SingularityLab_C2ProofContext_Geometry_NullSurface
-- name    : SingularityLab_C2ProofContext_Geometry_NullSurface
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:27:44.844756+00:00
-- url     : https://prove2.me/theorems/691c7182-9dfe-553b-8169-b25c4cd53021
-- title:
--   Singularity Theorems II: NullSurface construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.NullSurface`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzMetric.NullNormalPatch`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.V`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.casesOn`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.dim_two`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.finiteDimensional`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.immersion`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.isOpen_V`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.k`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mem_U`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk.noConfusion`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.ne_zero`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.noConfusion`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.normal`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.null`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rec`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.recOn`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.smooth_k`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.smooth_φ`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.spacelike`, `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.φ`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/NullSurface.lean, retained whole commands within lines 40–55. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/NullSurface.lean#L40-L55. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_d0.hex_da.Def_SingularityLab_C2ProofContext_Geometry_ExpMap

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
namespace SingularityLab.Geometry.LorentzMetric.IsVariation
end SingularityLab.Geometry.LorentzMetric.IsVariation
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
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
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- A spacelike 2-surface patch with a null normal field (coordinate-local). -/
structure NullNormalPatch (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] where
  V : Set F₂
  isOpen_V : IsOpen V
  φ : F₂ → E
  k : F₂ → E
  smooth_φ : ContDiffOn ℝ (⊤ : ℕ∞) φ V
  smooth_k : ContDiffOn ℝ (⊤ : ℕ∞) k V
  finiteDimensional : FiniteDimensional ℝ F₂
  dim_two : Module.finrank ℝ F₂ = 2
  immersion : ∀ y ∈ V, Function.Injective (fderiv ℝ φ y)
  mem_U : ∀ y ∈ V, φ y ∈ M.U
  spacelike : ∀ y ∈ V, ∀ u, u ≠ 0 → 0 < M.g (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y u)
  normal : ∀ y ∈ V, ∀ u, M.g (φ y) (k y) (fderiv ℝ φ y u) = 0
  null : ∀ y ∈ V, M.g (φ y) (k y) (k y) = 0
  ne_zero : ∀ y ∈ V, k y ≠ 0

variable {M}

namespace NullNormalPatch

variable (P : M.NullNormalPatch F₂) {y : F₂}



































end NullNormalPatch

end LorentzMetric

end SingularityLab.Geometry


