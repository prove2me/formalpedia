-- Prove2me | Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
-- name    : SingularityLab_C2ProofContext_MatrixODE_Calculus
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:18:03.515787+00:00
-- url     : https://prove2.me/theorems/167f3223-33f8-5d5b-90c7-51860465e228
-- title:
--   Singularity Theorems II: Calculus construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.MatrixODE.Calculus`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.MatrixODE.HasMDerivAt`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/Calculus.lean, retained whole commands within lines 21–23. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/Calculus.lean#L21-L23. The GitHub mirror push is a separate publication operation.

import Mathlib




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise derivative of a matrix-valued function. -/
def HasMDerivAt (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t

namespace HasMDerivAt

variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}































end HasMDerivAt

end SingularityLab.MatrixODE


