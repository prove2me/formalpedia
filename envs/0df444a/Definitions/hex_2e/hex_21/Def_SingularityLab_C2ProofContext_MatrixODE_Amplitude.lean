-- Prove2me | Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
-- name    : SingularityLab_C2ProofContext_MatrixODE_Amplitude
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:18:58.889368+00:00
-- url     : https://prove2.me/theorems/2e218669-0314-5e28-ad95-afe17ae68e7a
-- title:
--   Singularity Theorems II: Amplitude construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.MatrixODE.Amplitude`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.MatrixODE.amplitude`, `SingularityLab.MatrixODE.detRatio`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/Amplitude.lean, retained whole commands within lines 33–39. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/Amplitude.lean#L33-L39. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set

variable {d : ℕ}

/-- `det A(t) / det A(t₀)`. -/
noncomputable def detRatio (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ t : ℝ) : ℝ :=
  (A t).det / (A t₀).det

/-- Volume amplitude `W = exp(log r / d)` (equal to `r^{1/d}` on the branch `r > 0`). -/
noncomputable def amplitude (d : ℕ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (Real.log (detRatio A t₀ t) / d)

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ}





















end SingularityLab.MatrixODE


