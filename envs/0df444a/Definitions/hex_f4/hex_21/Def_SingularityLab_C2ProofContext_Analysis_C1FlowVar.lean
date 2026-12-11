-- Prove2me | Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
-- name    : SingularityLab_C2ProofContext_Analysis_C1FlowVar
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:18:03.527072+00:00
-- url     : https://prove2.me/theorems/f421d7e6-9ff3-5531-9826-55a91a7522ab
-- title:
--   Singularity Theorems II: C1FlowVar construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Analysis.C1FlowVar`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Analysis.LocalFlowData`, `SingularityLab.Analysis.LocalFlowData.Yderiv`, `SingularityLab.Analysis.LocalFlowData.Yinit`, `SingularityLab.Analysis.LocalFlowData.c1`, `SingularityLab.Analysis.LocalFlowData.casesOn`, `SingularityLab.Analysis.LocalFlowData.deriv`, `SingularityLab.Analysis.LocalFlowData.hC`, `SingularityLab.Analysis.LocalFlowData.hCb`, `SingularityLab.Analysis.LocalFlowData.hR`, `SingularityLab.Analysis.LocalFlowData.hRW`, `SingularityLab.Analysis.LocalFlowData.hT`, `SingularityLab.Analysis.LocalFlowData.hr`, `SingularityLab.Analysis.LocalFlowData.hrR`, `SingularityLab.Analysis.LocalFlowData.init`, `SingularityLab.Analysis.LocalFlowData.isOpen`, `SingularityLab.Analysis.LocalFlowData.lip`, `SingularityLab.Analysis.LocalFlowData.mem`, `SingularityLab.Analysis.LocalFlowData.mk`, `SingularityLab.Analysis.LocalFlowData.rec`, `SingularityLab.Analysis.LocalFlowData.recOn`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Analysis/C1FlowVar.lean, retained whole commands within lines 31–50. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Analysis/C1FlowVar.lean#L31-L50. The GitHub mirror push is a separate publication operation.

import Mathlib

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis




set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Internal hypothesis bundle: common local flow `α` and its linearization `Y` along `α`. -/
structure LocalFlowData (f : F → F) (W : Set F) (x₀ : F) (t₀ R r T C : ℝ) (α : F → ℝ → F)
    (L' : ℝ≥0) (Y : F → ℝ → F →L[ℝ] F) : Prop where
  isOpen : IsOpen W
  c1 : ContDiffOn ℝ 1 f W
  hR : 0 < R
  hr : 0 < r
  hT : 0 < T
  hC : 0 ≤ C
  hRW : closedBall x₀ R ⊆ W
  hrR : r < R
  hCb : ∀ y ∈ closedBall x₀ R, ‖fderiv ℝ f y‖ ≤ C
  init : ∀ x ∈ closedBall x₀ r, α x t₀ = x
  deriv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T),
    HasDerivWithinAt (α x) (f (α x t)) (Icc (t₀ - T) (t₀ + T)) t
  mem : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T), α x t ∈ closedBall x₀ R
  lip : ∀ t ∈ Icc (t₀ - T) (t₀ + T), LipschitzOnWith L' (α · t) (closedBall x₀ r)
  Yinit : ∀ x ∈ closedBall x₀ r, Y x t₀ = ContinuousLinearMap.id ℝ F
  Yderiv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T),
    HasDerivWithinAt (Y x) ((fderiv ℝ f (α x t)).comp (Y x t)) (Icc (t₀ - T) (t₀ + T)) t



namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}















end LocalFlowData

end SingularityLab.Analysis


