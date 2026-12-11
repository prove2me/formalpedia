-- Prove2me | Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
-- name    : SingularityLab_C2ProofContext_MatrixODE_Riccati
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:18:29.783033+00:00
-- url     : https://prove2.me/theorems/e158e86d-2b7c-5e25-bf41-63a0d97af340
-- title:
--   Singularity Theorems II: Riccati construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.MatrixODE.Riccati`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.MatrixODE.frobSq`, `SingularityLab.MatrixODE.shear`, `SingularityLab.MatrixODE.wronskian`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/Riccati.lean, retained whole commands within lines 35–46. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/Riccati.lean#L35-L46. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {d : ℕ}





/-- Shear `Σ = B − (θ/d) I`. -/
noncomputable def shear (A P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  expTensor A P - (theta A P / d) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Squared Frobenius norm. -/
def frobSq (S : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, S i j ^ 2



/-- Wronskian `Aᵀ P − Pᵀ A`. -/
def wronskian (A P : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := Aᵀ * P - Pᵀ * A

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}



























end SingularityLab.MatrixODE


