-- Prove2me | Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
-- name    : ExplainInfoDesign_Pooling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:23.74517+00:00
-- url     : https://prove2.me/theorems/4a6f295c-4f89-579b-90b5-e39547da8218
-- title:
--   (m+1)-pooling policies (Definition 4.1)
-- statement:
--   **Definition 4.1** (p. 16), with $m+1$ replaced by a parameter $d$. A policy $\pi$ with a finite signal space is **$d$-pooling** on $\Theta$ if it divides $\Theta$ into finitely many convex subsets $\Theta=\bigcup_i P_i$ and, for the states in each $P_i$, sends at most $d$ signals, inducing posterior means inside $P_i$.
--
--   Formally: the $P_i\subseteq\Theta$ are convex, cover $\Theta$ and overlap only in $F$-null sets; every signal $s$ belongs to one part `part s` and is sent ($F$-almost surely) only at its states; each part carries at most $d$ signals of positive probability, and their posterior means lie in the part. The MPC $G_\pi$ of an $(m+1)$-pooling policy is an $(m+1)$-pooling MPC. With $\Theta=[0,1]$ and $d=2$ this is the bi-pooling property.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Definition 4.1, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- `π` is a `d`-pooling policy on the state space `Θ` (Definition 4.1, p. 16, with `d = m + 1`):
it divides `Θ` into finitely many convex subsets `Θ = ⋃_{i} P_i` (overlapping only in `F`-null
sets); each signal `s` belongs to one part `part s` and is sent (`F`-almost surely) only at states
of that part; for the states of each part at most `d` signals (of positive probability) are sent,
and their posterior means lie inside the part.

The MPC `G_π` of a `(m+1)`-pooling policy is an `(m+1)`-pooling MPC. For `Θ = [0, 1]` and
`d = 2` this is the bi-pooling property of Definition 2.1. -/
def IsPooling (d : ℕ) (Θ : Set E) (F : Measure E) {K : ℕ} (π : Scheme E K) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set E) (part : Fin K → Fin n),
    (∀ i, Convex ℝ (P i)) ∧ (∀ i, P i ⊆ Θ) ∧ Θ ⊆ ⋃ i, P i ∧
    (∀ i j, i ≠ j → F (P i ∩ P j) = 0) ∧
    (∀ s, ∀ᵐ θ ∂F, θ ∉ P (part s) → π.sig s θ = 0) ∧
    (∀ i, (Finset.univ.filter (fun s : Fin K => part s = i ∧ 0 < sigProb F π s)).card ≤ d) ∧
    (∀ s, 0 < sigProb F π s → postMean F π s ∈ P (part s))

end ExplainInfoDesign


