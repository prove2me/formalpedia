-- Prove2me | Definitions.hex_26.hex_fc.Def_ExplainInfoDesign_OptSignaling
-- name    : ExplainInfoDesign_OptSignaling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:41.34601+00:00
-- url     : https://prove2.me/theorems/26fc2983-a780-5646-bc40-93043123c45e
-- title:
--   OPT_I(K): optimal expected utility over K-signaling schemes (eq. (1))
-- statement:
--   $\mathrm{OPT}_{\mathcal I}(K)=\max_{(S,\pi):|S|\le K}U(\pi)$ (eq. (1), p. 8): the designer's optimal expected utility when restricted to $K$-signaling schemes, for the instance $\mathcal I=(F,u)$.
--
--   **Formalization Note.** A real supremum over all $K$-signaling schemes. Under the standing assumptions (prior on a closed convex state space, interim utility with values in $[0,1]$) every $U(\pi)$ lies in $[0,1]$, so the supremum is over a nonempty (for $K\ge 1$) bounded set; that the maximum is attained is Lemma 4.1 / Corollary 4.1, not part of the definition.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, eq. (1), p. 8 (PDF 9)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- `OPT_I(K) = max_{(S, π) : |S| ≤ K} U(π)`, the designer's optimal expected utility over all
`K`-signaling schemes (arXiv:2508.14196v4, eq. (1), p. 8), for the instance `I = (F, u)`.

**Formalization Note.** Written as a real supremum; under the standing assumptions (`IsPrior` on a
closed convex state space and `IsUtility`) every `U(π)` lies in `[0, 1]`, so the supremum is
over a nonempty (for `K ≥ 1`) bounded set. Attainment of the maximum is not built in (it is
Lemma 4.1 / Corollary 4.1). -/
noncomputable def OPT (F : Measure E) (u : E → ℝ) (K : ℕ) : ℝ :=
  ⨆ π : Scheme E K, expUtil F u π

end ExplainInfoDesign


