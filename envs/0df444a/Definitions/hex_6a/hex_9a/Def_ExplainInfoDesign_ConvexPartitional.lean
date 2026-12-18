-- Prove2me | Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
-- name    : ExplainInfoDesign_ConvexPartitional
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:58.418991+00:00
-- url     : https://prove2.me/theorems/6a9aaca1-4888-557c-8063-ea658563ef77
-- title:
--   K-convex-partitional policies and OPT^convex_I(K) (Section 4.1)
-- statement:
--   **Convex-partitional policies** (Section 4.1, p. 14, footnote 6; Figure 3b, p. 20). A $K$-convex-partitional policy divides the state space into at most $K$ convex subsets $\Theta=P_1\cup\dots\cup P_K$ with non-overlapping interiors and reveals which subset contains the state: part $P_s$ has its own signal $s$, a state receives signal $s$ only if it lies in $P_s$, and a state in the interior of $P_s$ receives signal $s$ with probability one. A state on the common boundary of several parts may randomize among their signals (Figure 3b: "Randomization is allowed at the four states lying on the partition boundaries"); under a continuous prior these states are null (footnote 6).
--
--   $\mathrm{OPT}^{\mathrm{convex}}_{\mathcal I}(K)$ is the optimal expected utility over $K$-convex-partitional policies (real supremum).
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Section 4.1, p. 14 (PDF 15), footnote 6; Figure 3, p. 20 (PDF 21)

import Mathlib
import Definitions.hex_26.hex_fc.Def_ExplainInfoDesign_OptSignaling

open MeasureTheory Set

namespace ExplainInfoDesign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- `π` is a `K`-convex-partitional information policy on the state space `Θ` (Section 4.1,
p. 14, footnote 6; Figure 3b, p. 20): there are at most `K` convex parts `P_1, …, P_K ⊆ Θ` with
pairwise non-overlapping interiors and `Θ = P_1 ∪ ⋯ ∪ P_K`; part `P_s` has its own signal `s`;
a state is sent signal `s` only if it lies in `P_s`, and a state in the interior of `P_s` is sent
signal `s` with probability one. A state on the common boundary of several parts may randomize
among their signals ("Randomization is allowed at the four states lying on the partition
boundaries", Figure 3b); under a continuous prior those states are null (footnote 6). -/
def IsConvexPartitional (Θ : Set E) {K : ℕ} (π : Scheme E K) : Prop :=
  ∃ P : Fin K → Set E, (∀ s, Convex ℝ (P s)) ∧ (∀ s, P s ⊆ Θ) ∧ Θ ⊆ ⋃ s, P s ∧
    (∀ s t, s ≠ t → Disjoint (interior (P s)) (interior (P t))) ∧
    (∀ s, ∀ θ ∈ Θ, π.sig s θ ≠ 0 → θ ∈ P s) ∧
    (∀ s, ∀ θ ∈ Θ, θ ∈ interior (P s) → π.sig s θ = 1)

/-- `OPT^convex_I(K)`, the optimal expected utility over `K`-convex-partitional policies on `Θ`
(Theorem 4.1, p. 14). Real supremum, as for `OPT`. -/
noncomputable def OPTconvex (Θ : Set E) (F : Measure E) (u : E → ℝ) (K : ℕ) : ℝ :=
  ⨆ π : {π : Scheme E K // IsConvexPartitional Θ π}, expUtil F u π.1

end ExplainInfoDesign


