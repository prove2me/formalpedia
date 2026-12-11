-- Prove2me | Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
-- name    : SingularityLab_C2ProofContext_MatrixODE_IndexForm
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:19:35.453962+00:00
-- url     : https://prove2.me/theorems/71000f8d-ffee-56f6-b487-cdb492273402
-- title:
--   Singularity Theorems II: IndexForm construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.MatrixODE.IndexForm`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.MatrixODE.HasVDerivAt`, `SingularityLab.MatrixODE.indexForm`, `SingularityLab.MatrixODE.indexIntegrand`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/IndexForm.lean, retained whole commands within lines 31–63. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/IndexForm.lean#L31-L63. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude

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

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}

/-- Entrywise derivative of a vector-valued function. -/
def HasVDerivAt (V : ℝ → Fin d → ℝ) (V' : Fin d → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => V s i) (V' i) t

variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}







/-- Index-form integrand `|V'|² − ⟨K V, V⟩`. -/
def indexIntegrand (K : Matrix (Fin d) (Fin d) ℝ) (V V' : Fin d → ℝ) : ℝ :=
  V' ⬝ᵥ V' - (K *ᵥ V) ⬝ᵥ V

/-- Index form on `[a,b]`. -/
noncomputable def indexForm (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (V V' : ℝ → Fin d → ℝ)
    (a b : ℝ) : ℝ :=
  ∫ t in a..b, indexIntegrand (K t) (V t) (V' t)



variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}













section Regular

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}





end Regular



section PointSource

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}







end PointSource

end SingularityLab.MatrixODE


