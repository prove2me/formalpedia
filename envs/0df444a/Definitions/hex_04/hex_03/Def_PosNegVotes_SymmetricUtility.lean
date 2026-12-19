-- Prove2me | Definitions.hex_04.hex_03.Def_PosNegVotes_SymmetricUtility
-- name    : PosNegVotes_SymmetricUtility
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:27.078906+00:00
-- url     : https://prove2.me/theorems/0403ccf6-811a-5e6c-99d8-938cb4eddce8
-- title:
--   Complete outcomes $P(W)$, utilities $u_i$, $\mathrm{avgsat}_S$ and Definition 1 ($\ell$-cohesive, strongly $\ell$-cohesive)
-- statement:
--   In the **symmetric utility model** every candidate $c$ has a virtual negative counterpart $\neg c$ (selecting $\neg c$ means rejecting $c$). A committee $W \subseteq C$ induces the **complete outcome** $P(W) = W \cup \{\neg c : c \notin W\}$. With $U_i = A_i \cup \neg D_i$, the **utility** of voter $i$ is
--   $$u_i(W) = |A_i \cap W| + |\neg D_i \cap P(W)| = |A_i \cap W| + |D_i \setminus W|,$$
--   and the **average satisfaction** of a group $S$ is $\mathrm{avgsat}_S(W) = \frac{1}{|S|}\sum_{i \in S} u_i(W)$.
--
--   **Definition 1.** A group $S$ is **$\ell$-cohesive** if $\ell \le \frac{|S|}{n}\big(|D_S| + \min(k, |A_S|)\big)$, and **strongly $\ell$-cohesive** if $\ell \le \frac{|S|}{n}\min(k, |A_S| + |D_S|)$.
--
--   **Formalization Note** $C \cup \neg C$ is the disjoint union $C \oplus C$. Outcomes are complete outcomes of committees (the paper restricts to complete outcomes without loss of generality, PDF p. 6). $\ell$ is a real number. For $S = \emptyset$, $\mathrm{avgsat}_\emptyset = 0$ by the Lean convention $x/0 = 0$.
-- source:
--   Kraiczy, Papasotiropoulos, Pierczyński, Skowron, Proportional Committee Elections with Positive and Negative Votes, arXiv:2503.01985v2, §3, Definition 1, PDF pp. 6–7

import Mathlib
import Definitions.hex_c6.hex_9f.Def_PosNegVotes_Election

namespace PosNegVotes

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- The **complete outcome** `P(W) = W ∪ {¬c | c ∉ W}` induced by a committee `W ⊆ C` in the
symmetric utility model (§3, PDF p. 6).

**Formalization Note** The augmented candidate set `C ∪ ¬C` is `C ⊕ C`: `Sum.inl c` is the
candidate `c` and `Sum.inr c` its virtual negative counterpart `¬c`. -/
def completeOutcome (W : Finset C) : Finset (C ⊕ C) := W.disjSum Wᶜ

namespace Election

variable (E : Election V C)

/-- `U_i = A_i ∪ ¬D_i`, the positive and negative candidates that contribute to voter `i`'s
satisfaction (§3.2, PDF p. 9), as a subset of `C ⊕ C`. -/
def ballotItems (i : V) : Finset (C ⊕ C) := (E.A i).disjSum (E.D i)

/-- Utility in the symmetric model, `u_i(W) = |A_i ∩ W| + |¬D_i ∩ W|` (§3, PDF p. 7), evaluated on
the complete outcome `P(W)`: `u_i(W) = |U_i ∩ P(W)| = |A_i ∩ W| + |D_i ∖ W|`.

**Formalization Note** The paper restricts attention to complete outcomes without loss of
generality (PDF p. 6), so a committee `W ⊆ C` stands for `P(W)`. -/
def utility (i : V) (W : Finset C) : ℕ := (E.ballotItems i ∩ completeOutcome W).card

/-- Average satisfaction `avgsat_S(W) = (1/|S|) ∑_{i ∈ S} u_i(W)` (§3, PDF p. 7).

**Formalization Note** For `S = ∅` the paper's quotient is undefined; Lean's `x / 0 = 0` gives
`avgsat_∅(W) = 0`. -/
noncomputable def avgsat (S : Finset V) (W : Finset C) : ℝ :=
  (∑ i ∈ S, (E.utility i W : ℝ)) / S.card

/-- **Definition 1** (PDF p. 6): `S` is `ℓ`-cohesive if
`ℓ ⩽ |S|/n · (|D_S| + min(k, |A_S|))`.

**Formalization Note** `ℓ` is a real number (the paper does not restrict it; the proof of
Theorem 4 uses `ℓ = α(2k + y)` with real `α`). -/
def IsCohesive (S : Finset V) (ℓ : ℝ) : Prop :=
  ℓ ≤ (S.card : ℝ) / (Fintype.card V : ℝ) *
    (((E.commonDisapproved S).card : ℝ) + ((min E.k (E.commonApproved S).card : ℕ) : ℝ))

/-- **Definition 1** (PDF p. 6): `S` is strongly `ℓ`-cohesive if
`ℓ ⩽ |S|/n · min(k, |A_S| + |D_S|)`. -/
def IsStronglyCohesive (S : Finset V) (ℓ : ℝ) : Prop :=
  ℓ ≤ (S.card : ℝ) / (Fintype.card V : ℝ) *
    ((min E.k ((E.commonApproved S).card + (E.commonDisapproved S).card) : ℕ) : ℝ)

end Election

end PosNegVotes


