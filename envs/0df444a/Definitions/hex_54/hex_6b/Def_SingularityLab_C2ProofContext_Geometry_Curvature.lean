-- Prove2me | Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
-- name    : SingularityLab_C2ProofContext_Geometry_Curvature
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:19:12.438405+00:00
-- url     : https://prove2.me/theorems/546ba7f4-33b0-5409-8545-72e9ec6c823b
-- title:
--   Singularity Theorems II: Curvature construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.Curvature`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.hasDerivAt_line`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/Curvature.lean, retained whole commands within lines 31–38. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/Curvature.lean#L31-L38. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative along the line `s ↦ x + s • e`. -/
theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (e : E) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f x e) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h



namespace LorentzMetric

variable [FiniteDimensional ℝ E] (M : LorentzMetric E) {x : E}





































end LorentzMetric

end SingularityLab.Geometry


