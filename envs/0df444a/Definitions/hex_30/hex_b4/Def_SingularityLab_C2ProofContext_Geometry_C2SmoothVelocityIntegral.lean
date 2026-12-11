-- Prove2me | Definitions.hex_30.hex_b4.Def_SingularityLab_C2ProofContext_Geometry_C2SmoothVelocityIntegral
-- name    : SingularityLab_C2ProofContext_Geometry_C2SmoothVelocityIntegral
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:18:02.986785+00:00
-- url     : https://prove2.me/theorems/30b47fbc-720d-582a-9caa-407f56e595db
-- title:
--   Singularity Theorems II: C2SmoothVelocityIntegral construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2SmoothVelocityIntegral`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.c2SmoothPrimitive`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2SmoothVelocityIntegral.lean, retained whole commands within lines 62–64. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2SmoothVelocityIntegral.lean#L62-L64. The GitHub mirror push is a separate publication operation.

import Mathlib
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]



/-- Explicit primitive, whose C-infinity regularity is proved below. -/
noncomputable def c2SmoothPrimitive (a : ℝ) (x₀ : E) (w : ℝ → E) (t : ℝ) : E :=
  x₀ + ∫ u in a..t, w u









end SingularityLab.Geometry


