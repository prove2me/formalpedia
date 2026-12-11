-- Prove2me | Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
-- name    : SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:20:38.649176+00:00
-- url     : https://prove2.me/theorems/431fa8cd-5fc3-57e4-86ef-8a1030a7fb5d
-- title:
--   Singularity Theorems II: PlateauAverage construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.MatrixODE.PlateauAverage`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.MatrixODE.PlateauAverageNonneg`, `SingularityLab.MatrixODE.plateauQ`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/PlateauAverage.lean, retained whole commands within lines 49–57. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/PlateauAverage.lean#L49-L57. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}



/-- `Q_r(t₀,R) = ∫_{t₀−2R}^{t₀+2R} plateau((t − t₀)/R)² r(t) dt`: the plateau-weighted integral
of `r` (not divided by `R`). -/
noncomputable def plateauQ (r : ℝ → ℝ) (t₀ R : ℝ) : ℝ :=
  ∫ t in (t₀ - 2 * R)..(t₀ + 2 * R), bumpAt t₀ R t ^ 2 * r t

/-- **Plateau-average non-negativity** (SG-05 contract §1): for every centre `t₀` and every
`ε > 0` there is `R₀ ≥ 1` such that `Q_r(t₀,R) ≥ −ε` for **all** `R ≥ R₀`. -/
def PlateauAverageNonneg (r : ℝ → ℝ) : Prop :=
  ∀ t₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → -ε ≤ plateauQ r t₀ R























end SingularityLab.MatrixODE


