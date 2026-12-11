-- Prove2me | Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
-- name    : SingularityLab_C2ProofContext_MatrixODE_TidalVanish
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:19:59.542104+00:00
-- url     : https://prove2.me/theorems/3b8f986a-cc77-539c-b2ff-28b20c024661
-- title:
--   Singularity Theorems II: TidalVanish construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.MatrixODE.TidalVanish`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.MatrixODE.bumpAt`, `SingularityLab.MatrixODE.bumpAt'`, `SingularityLab.MatrixODE.plateau`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/TidalVanish.lean, retained whole commands within lines 39–95. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/TidalVanish.lean#L39-L95. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm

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



/-- Smooth plateau: `1` on `[-1,1]`, `0` outside `(-2,2)`, values in `[0,1]`. -/
noncomputable def plateau (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 2) * Real.smoothTransition (2 - u)



















/-- Rescaled plateau around `t₀` of half-width `r`. -/
noncomputable def bumpAt (t₀ r t : ℝ) : ℝ := plateau ((t - t₀) / r)

/-- Derivative of the rescaled plateau. -/
noncomputable def bumpAt' (t₀ r t : ℝ) : ℝ := deriv plateau ((t - t₀) / r) / r


































end SingularityLab.MatrixODE


