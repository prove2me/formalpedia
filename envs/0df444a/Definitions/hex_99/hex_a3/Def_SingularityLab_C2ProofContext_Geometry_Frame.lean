-- Prove2me | Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
-- name    : SingularityLab_C2ProofContext_Geometry_Frame
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:20:36.342595+00:00
-- url     : https://prove2.me/theorems/99a39aa9-2135-59c0-9d39-21dad26dc420
-- title:
--   Singularity Theorems II: Frame construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.Frame`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.dualBasis`, `SingularityLab.Geometry.dual_linearIndependent`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/Frame.lean, retained whole commands within lines 38–50. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/Frame.lean#L38-L50. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section DualFrame

variable {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E}

theorem dual_linearIndependent (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0) :
    LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h := congrArg (B (b' a)) hc
  simp only [map_sum, map_smul, smul_eq_mul, hdual, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  exact h

/-- The basis given by a frame with a dual frame. -/
noncomputable def dualBasis (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) : Module.Basis (Fin (m + 1)) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank (dual_linearIndependent hdual) (by simp [hdim])









end DualFrame

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

section Pointwise

variable {x T k l : E} {e : Fin d → E}

















end Pointwise





























end LorentzMetric

end SingularityLab.Geometry


